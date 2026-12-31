// Lean compiler output
// Module: Lean.Meta.PProdN
// Imports: public import Lean.Meta.Transform import Init.Data.Range.Polymorphic.Iterators import Init.Omega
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_expr_dbg_to_string(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isSort(lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_sortLevel_x21(lean_object*);
lean_object* lean_array_get_size(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Level_isAlwaysZero(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_isProj(lean_object*);
lean_object* l_Lean_Expr_projExpr_x21(lean_object*);
lean_object* l_Lean_Expr_projIdx_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Array_ofFn___redArg(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkPProd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PProd"};
static const lean_object* l_Lean_Meta_mkPProd___closed__0 = (const lean_object*)&l_Lean_Meta_mkPProd___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkPProd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPProd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 14, 124, 134, 125, 191, 184, 142)}};
static const lean_object* l_Lean_Meta_mkPProd___closed__1 = (const lean_object*)&l_Lean_Meta_mkPProd___closed__1_value;
static const lean_string_object l_Lean_Meta_mkPProd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Meta_mkPProd___closed__2 = (const lean_object*)&l_Lean_Meta_mkPProd___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkPProd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPProd___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Meta_mkPProd___closed__3 = (const lean_object*)&l_Lean_Meta_mkPProd___closed__3_value;
static lean_once_cell_t l_Lean_Meta_mkPProd___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkPProd___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPProd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkPProdMk___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Meta_mkPProdMk___closed__0 = (const lean_object*)&l_Lean_Meta_mkPProdMk___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkPProdMk___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPProd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 14, 124, 134, 125, 191, 184, 142)}};
static const lean_ctor_object l_Lean_Meta_mkPProdMk___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkPProdMk___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkPProdMk___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 171, 224, 173, 195, 175, 128, 27)}};
static const lean_object* l_Lean_Meta_mkPProdMk___closed__1 = (const lean_object*)&l_Lean_Meta_mkPProdMk___closed__1_value;
static const lean_string_object l_Lean_Meta_mkPProdMk___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l_Lean_Meta_mkPProdMk___closed__2 = (const lean_object*)&l_Lean_Meta_mkPProdMk___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkPProdMk___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPProd___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l_Lean_Meta_mkPProdMk___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkPProdMk___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_mkPProdMk___closed__2_value),LEAN_SCALAR_PTR_LITERAL(58, 46, 244, 208, 18, 71, 77, 162)}};
static const lean_object* l_Lean_Meta_mkPProdMk___closed__3 = (const lean_object*)&l_Lean_Meta_mkPProdMk___closed__3_value;
static lean_once_cell_t l_Lean_Meta_mkPProdMk___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkPProdMk___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPProdMk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdMk___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkPProdFst_spec__0(lean_object*);
static const lean_string_object l_Lean_Meta_mkPProdFst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Meta.PProdN"};
static const lean_object* l_Lean_Meta_mkPProdFst___closed__0 = (const lean_object*)&l_Lean_Meta_mkPProdFst___closed__0_value;
static const lean_string_object l_Lean_Meta_mkPProdFst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Meta.mkPProdFst"};
static const lean_object* l_Lean_Meta_mkPProdFst___closed__1 = (const lean_object*)&l_Lean_Meta_mkPProdFst___closed__1_value;
static const lean_string_object l_Lean_Meta_mkPProdFst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "mkPProdFst: cannot handle "};
static const lean_object* l_Lean_Meta_mkPProdFst___closed__2 = (const lean_object*)&l_Lean_Meta_mkPProdFst___closed__2_value;
static const lean_string_object l_Lean_Meta_mkPProdFst___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\nof type "};
static const lean_object* l_Lean_Meta_mkPProdFst___closed__3 = (const lean_object*)&l_Lean_Meta_mkPProdFst___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdFst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdFst___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPProdFstM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdFstM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Meta.PProdN.0.Lean.Meta.mkTypeSnd"};
static const lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___closed__0 = (const lean_object*)&l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___closed__0_value;
static const lean_string_object l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "mkTypeSnd: cannot handle type "};
static const lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___closed__1 = (const lean_object*)&l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_mkPProdSnd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Meta.mkPProdSnd"};
static const lean_object* l_Lean_Meta_mkPProdSnd___closed__0 = (const lean_object*)&l_Lean_Meta_mkPProdSnd___closed__0_value;
static const lean_string_object l_Lean_Meta_mkPProdSnd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "mkPProdSnd: cannot handle "};
static const lean_object* l_Lean_Meta_mkPProdSnd___closed__1 = (const lean_object*)&l_Lean_Meta_mkPProdSnd___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdSnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdSnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPProdSndM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdSndM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_PProdN_genMk___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_PProdN_genMk___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__1;
static const lean_closure_object l_Lean_Meta_PProdN_genMk___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_PProdN_genMk___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_PProdN_genMk___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_PProdN_genMk___redArg___closed__3_value;
static const lean_closure_object l_Lean_Meta_PProdN_genMk___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_PProdN_genMk___redArg___closed__4_value;
static const lean_closure_object l_Lean_Meta_PProdN_genMk___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_PProdN_genMk___redArg___closed__5_value;
static const lean_closure_object l_Lean_Meta_PProdN_genMk___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_PProdN_genMk___redArg___closed__6_value;
static const lean_string_object l_Lean_Meta_PProdN_genMk___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Meta.PProdN.genMk"};
static const lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_PProdN_genMk___redArg___closed__7_value;
static const lean_string_object l_Lean_Meta_PProdN_genMk___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "assertion violation: !xs.isEmpty\n  "};
static const lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_PProdN_genMk___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Meta_PProdN_genMk___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_PProdN_genMk___redArg___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_genMk___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_genMk___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_genMk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_genMk___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_PProdN_pack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_mkPProd___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_PProdN_pack___closed__0 = (const lean_object*)&l_Lean_Meta_PProdN_pack___closed__0_value;
static const lean_string_object l_Lean_Meta_PProdN_pack___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PUnit"};
static const lean_object* l_Lean_Meta_PProdN_pack___closed__1 = (const lean_object*)&l_Lean_Meta_PProdN_pack___closed__1_value;
static const lean_ctor_object l_Lean_Meta_PProdN_pack___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_PProdN_pack___closed__1_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 158, 141, 176, 162, 235, 153)}};
static const lean_object* l_Lean_Meta_PProdN_pack___closed__2 = (const lean_object*)&l_Lean_Meta_PProdN_pack___closed__2_value;
static const lean_string_object l_Lean_Meta_PProdN_pack___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Meta_PProdN_pack___closed__3 = (const lean_object*)&l_Lean_Meta_PProdN_pack___closed__3_value;
static const lean_ctor_object l_Lean_Meta_PProdN_pack___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_PProdN_pack___closed__3_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Meta_PProdN_pack___closed__4 = (const lean_object*)&l_Lean_Meta_PProdN_pack___closed__4_value;
static lean_once_cell_t l_Lean_Meta_PProdN_pack___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_PProdN_pack___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_pack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_pack___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_PProdN_unpack___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_PProdN_unpack___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_PProdN_unpack___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_unpack___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_unpack___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_unpack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_unpack___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_PProdN_mk___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_mkPProdMk___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_PProdN_mk___closed__0 = (const lean_object*)&l_Lean_Meta_PProdN_mk___closed__0_value;
static const lean_string_object l_Lean_Meta_PProdN_mk___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l_Lean_Meta_PProdN_mk___closed__1 = (const lean_object*)&l_Lean_Meta_PProdN_mk___closed__1_value;
static const lean_ctor_object l_Lean_Meta_PProdN_mk___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_PProdN_pack___closed__1_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 158, 141, 176, 162, 235, 153)}};
static const lean_ctor_object l_Lean_Meta_PProdN_mk___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_PProdN_mk___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_PProdN_mk___closed__1_value),LEAN_SCALAR_PTR_LITERAL(146, 91, 82, 196, 249, 72, 203, 194)}};
static const lean_object* l_Lean_Meta_PProdN_mk___closed__2 = (const lean_object*)&l_Lean_Meta_PProdN_mk___closed__2_value;
static const lean_ctor_object l_Lean_Meta_PProdN_mk___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_PProdN_pack___closed__3_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_ctor_object l_Lean_Meta_PProdN_mk___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_PProdN_mk___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_mkPProdMk___closed__2_value),LEAN_SCALAR_PTR_LITERAL(177, 152, 123, 219, 220, 182, 189, 250)}};
static const lean_object* l_Lean_Meta_PProdN_mk___closed__3 = (const lean_object*)&l_Lean_Meta_PProdN_mk___closed__3_value;
static lean_once_cell_t l_Lean_Meta_PProdN_mk___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_PProdN_mk___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_mk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_mk___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_proj(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_proj___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_projs___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_projs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_projs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_projM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_projM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_PProdN_packLambdas_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_PProdN_packLambdas_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_PProdN_packLambdas_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_PProdN_packLambdas_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_PProdN_packLambdas___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Meta.PProdN.packLambdas"};
static const lean_object* l_Lean_Meta_PProdN_packLambdas___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_PProdN_packLambdas___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_PProdN_packLambdas___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 159, .m_capacity = 159, .m_length = 158, .m_data = "assertion violation: sort.isSort\n    -- NB: Use beta, not instantiateLambda; when constructing the belowDict below\n    -- we pass `C`, a plain FVar, here\n    "};
static const lean_object* l_Lean_Meta_PProdN_packLambdas___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_PProdN_packLambdas___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Meta_PProdN_packLambdas___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_PProdN_packLambdas___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_packLambdas___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_packLambdas___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_packLambdas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_packLambdas___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_mkLambdas___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_mkLambdas___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_mkLambdas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_mkLambdas___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_stripProjs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_stripProjs___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_reduceProjs___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "right"};
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPProd___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 204, 165, 192, 253, 41, 237, 145)}};
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__1_value;
static const lean_string_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "snd"};
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__2_value;
static const lean_ctor_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPProd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 14, 124, 134, 125, 191, 184, 142)}};
static const lean_ctor_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(43, 95, 219, 7, 221, 204, 133, 76)}};
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__3 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__3_value;
static const lean_string_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "left"};
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__4_value;
static const lean_ctor_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPProd___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(12, 252, 227, 83, 88, 185, 40, 148)}};
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__5 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__5_value;
static const lean_string_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fst"};
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__6 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPProd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 14, 124, 134, 125, 191, 184, 142)}};
static const lean_ctor_object l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(50, 180, 76, 247, 52, 250, 163, 59)}};
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__7 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_reduceProjs___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__0;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__1;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_PProdN_reduceProjs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_PProdN_reduceProjs___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___closed__0 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___closed__0_value;
static const lean_closure_object l_Lean_Meta_PProdN_reduceProjs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_PProdN_reduceProjs___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_PProdN_reduceProjs___closed__1 = (const lean_object*)&l_Lean_Meta_PProdN_reduceProjs___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_reduceProjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_reduceProjs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_mkPProd___closed__4(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_box(0);
v___x_8_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__3));
v___x_9_ = l_Lean_Expr_const___override(v___x_8_, v___x_7_);
return v___x_9_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPProd(lean_object* v_e1_10_, lean_object* v_e2_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_){
_start:
{
lean_object* v___y_17_; uint8_t v___y_18_; 
lean_inc_ref(v_e1_10_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_e1_10_, v_a_12_, v_a_13_, v_a_14_, v_a_15_);
v___y_17_ = _res.v0;
v___y_18_ = _res.v1;
}
if (v___y_18_ == 0)
{
lean_object* v___y_19_; uint8_t v___y_20_; 
lean_inc_ref(v_e2_11_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_e2_11_, v_a_12_, v_a_13_, v_a_14_, v_a_15_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
if (v___y_20_ == 0)
{
uint8_t v___x_29_; 
v___x_29_ = l_Lean_Level_isAlwaysZero(v___y_17_);
if (v___x_29_ == 0)
{
goto v___jp_21_;
}
else
{
uint8_t v___x_30_; 
v___x_30_ = l_Lean_Level_isAlwaysZero(v___y_19_);
if (v___x_30_ == 0)
{
goto v___jp_21_;
}
else
{
lean_object* v___x_31_; lean_object* v___x_32_; uint8_t v_tag_33_; 
lean_dec(v___y_19_);
lean_dec(v___y_17_);
v___x_31_ = lean_obj_once(&l_Lean_Meta_mkPProd___closed__4, &l_Lean_Meta_mkPProd___closed__4_once, _init_l_Lean_Meta_mkPProd___closed__4);
v___x_32_ = l_Lean_mkAppB(v___x_31_, v_e1_10_, v_e2_11_);
v_tag_33_ = 0;
struct lean_results_1 _res = {v___x_32_, v_tag_33_};
return _res;
}
}
v___jp_21_:
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; uint8_t v_tag_28_; 
v___x_22_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__1));
v___x_23_ = lean_box(0);
v___x_24_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_24_, 0, v___y_19_);
lean_ctor_set(v___x_24_, 1, v___x_23_);
v___x_25_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_25_, 0, v___y_17_);
lean_ctor_set(v___x_25_, 1, v___x_24_);
v___x_26_ = l_Lean_Expr_const___override(v___x_22_, v___x_25_);
v___x_27_ = l_Lean_mkAppB(v___x_26_, v_e1_10_, v_e2_11_);
v_tag_28_ = 0;
struct lean_results_1 _res = {v___x_27_, v_tag_28_};
return _res;
}
}
else
{
uint8_t v_tag_34_; 
lean_dec(v___y_17_);
lean_dec_ref(v_e2_11_);
lean_dec_ref(v_e1_10_);
v_tag_34_ = 1;
struct lean_results_1 _res = {v___y_19_, v_tag_34_};
return _res;
}
}
else
{
uint8_t v_tag_35_; 
lean_dec_ref(v_e2_11_);
lean_dec_ref(v_e1_10_);
v_tag_35_ = 1;
struct lean_results_1 _res = {v___y_17_, v_tag_35_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProd___boxed(lean_object* v_e1_36_, lean_object* v_e2_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkPProd(v_e1_36_, v_e2_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v_a_41_);
lean_dec_ref(v_a_40_);
lean_dec(v_a_39_);
lean_dec_ref(v_a_38_);
return v_res_43_;
}
}
static lean_object* _init_l_Lean_Meta_mkPProdMk___closed__4(void){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_52_ = lean_box(0);
v___x_53_ = ((lean_object*)(l_Lean_Meta_mkPProdMk___closed__3));
v___x_54_ = l_Lean_Expr_const___override(v___x_53_, v___x_52_);
return v___x_54_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPProdMk(lean_object* v_e1_55_, lean_object* v_e2_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v___x_62_; 
lean_inc_ref(v_e1_55_);
v___x_62_ = lean_infer_type(v_e1_55_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
if (lean_ptr_tag(v___x_62_) == 0)
{
lean_object* v_a_63_; lean_object* v___x_64_; 
v_a_63_ = lean_ctor_get(v___x_62_, 0);
lean_inc(v_a_63_);
lean_dec_ref_known(v___x_62_, 1);
lean_inc_ref(v_e2_56_);
v___x_64_ = lean_infer_type(v_e2_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
if (lean_ptr_tag(v___x_64_) == 0)
{
lean_object* v_a_65_; lean_object* v___y_66_; uint8_t v___y_67_; 
v_a_65_ = lean_ctor_get(v___x_64_, 0);
lean_inc(v_a_65_);
lean_dec_ref_known(v___x_64_, 1);
lean_inc(v_a_63_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_63_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
v___y_66_ = _res.v0;
v___y_67_ = _res.v1;
}
if (v___y_67_ == 0)
{
lean_object* v___y_68_; uint8_t v___y_69_; 
lean_inc(v_a_65_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_65_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
v___y_68_ = _res.v0;
v___y_69_ = _res.v1;
}
if (v___y_69_ == 0)
{
uint8_t v___x_78_; 
v___x_78_ = l_Lean_Level_isAlwaysZero(v___y_66_);
if (v___x_78_ == 0)
{
goto v___jp_70_;
}
else
{
uint8_t v___x_79_; 
v___x_79_ = l_Lean_Level_isAlwaysZero(v___y_68_);
if (v___x_79_ == 0)
{
goto v___jp_70_;
}
else
{
lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v_tag_82_; 
lean_dec(v___y_68_);
lean_dec(v___y_66_);
v___x_80_ = lean_obj_once(&l_Lean_Meta_mkPProdMk___closed__4, &l_Lean_Meta_mkPProdMk___closed__4_once, _init_l_Lean_Meta_mkPProdMk___closed__4);
v___x_81_ = l_Lean_mkApp4(v___x_80_, v_a_63_, v_a_65_, v_e1_55_, v_e2_56_);
v_tag_82_ = 0;
struct lean_results_1 _res = {v___x_81_, v_tag_82_};
return _res;
}
}
v___jp_70_:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v_tag_77_; 
v___x_71_ = ((lean_object*)(l_Lean_Meta_mkPProdMk___closed__1));
v___x_72_ = lean_box(0);
v___x_73_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_73_, 0, v___y_68_);
lean_ctor_set(v___x_73_, 1, v___x_72_);
v___x_74_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_74_, 0, v___y_66_);
lean_ctor_set(v___x_74_, 1, v___x_73_);
v___x_75_ = l_Lean_Expr_const___override(v___x_71_, v___x_74_);
v___x_76_ = l_Lean_mkApp4(v___x_75_, v_a_63_, v_a_65_, v_e1_55_, v_e2_56_);
v_tag_77_ = 0;
struct lean_results_1 _res = {v___x_76_, v_tag_77_};
return _res;
}
}
else
{
uint8_t v_tag_83_; 
lean_dec(v___y_66_);
lean_dec(v_a_65_);
lean_dec(v_a_63_);
lean_dec_ref(v_e2_56_);
lean_dec_ref(v_e1_55_);
v_tag_83_ = 1;
struct lean_results_1 _res = {v___y_68_, v_tag_83_};
return _res;
}
}
else
{
uint8_t v_tag_84_; 
lean_dec(v_a_65_);
lean_dec(v_a_63_);
lean_dec_ref(v_e2_56_);
lean_dec_ref(v_e1_55_);
v_tag_84_ = 1;
struct lean_results_1 _res = {v___y_66_, v_tag_84_};
return _res;
}
}
else
{
lean_dec(v_a_63_);
lean_dec_ref(v_e2_56_);
lean_dec_ref(v_e1_55_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_64_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_64_);
lean_dec_ref(v___x_64_);
return _res;
}
}
else
{
lean_dec_ref(v_e2_56_);
lean_dec_ref(v_e1_55_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_62_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_62_);
lean_dec_ref(v___x_62_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdMk___boxed(lean_object* v_e1_85_, lean_object* v_e2_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkPProdMk(v_e1_85_, v_e2_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_);
v_res_92_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_92_, 0, _res.v0);
}
lean_dec(v_a_90_);
lean_dec_ref(v_a_89_);
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkPProdFst_spec__0(lean_object* v_msg_93_){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_94_ = l_Lean_instInhabitedExpr;
v___x_95_ = lean_panic_fn_borrowed(v___x_94_, v_msg_93_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdFst(lean_object* v_t_100_, lean_object* v_e_101_){
_start:
{
lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_116_ = l_Lean_Expr_cleanupAnnotations(v_t_100_);
v___x_117_ = l_Lean_Expr_isApp(v___x_116_);
if (v___x_117_ == 0)
{
lean_dec_ref(v___x_116_);
goto v___jp_102_;
}
else
{
lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_118_ = l_Lean_Expr_appFnCleanup___redArg(v___x_116_);
lean_dec_ref(v___x_116_);
v___x_119_ = l_Lean_Expr_isApp(v___x_118_);
if (v___x_119_ == 0)
{
lean_dec_ref(v___x_118_);
goto v___jp_102_;
}
else
{
lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v___x_120_ = l_Lean_Expr_appFnCleanup___redArg(v___x_118_);
lean_dec_ref(v___x_118_);
v___x_121_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__3));
v___x_122_ = l_Lean_Expr_isConstOf(v___x_120_, v___x_121_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; uint8_t v___x_124_; 
v___x_123_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__1));
v___x_124_ = l_Lean_Expr_isConstOf(v___x_120_, v___x_123_);
lean_dec_ref(v___x_120_);
if (v___x_124_ == 0)
{
goto v___jp_102_;
}
else
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = lean_unsigned_to_nat(0u);
v___x_126_ = l_Lean_Expr_proj___override(v___x_123_, v___x_125_, v_e_101_);
return v___x_126_;
}
}
else
{
lean_object* v___x_127_; lean_object* v___x_128_; 
lean_dec_ref(v___x_120_);
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = l_Lean_Expr_proj___override(v___x_121_, v___x_127_, v_e_101_);
return v___x_128_;
}
}
}
v___jp_102_:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_103_ = ((lean_object*)(l_Lean_Meta_mkPProdFst___closed__0));
v___x_104_ = ((lean_object*)(l_Lean_Meta_mkPProdFst___closed__1));
v___x_105_ = lean_unsigned_to_nat(60u);
v___x_106_ = lean_unsigned_to_nat(9u);
v___x_107_ = ((lean_object*)(l_Lean_Meta_mkPProdFst___closed__2));
v___x_108_ = lean_expr_dbg_to_string(v_e_101_);
lean_dec_ref(v_e_101_);
v___x_109_ = lean_string_append(v___x_107_, v___x_108_);
lean_dec_ref(v___x_108_);
v___x_110_ = ((lean_object*)(l_Lean_Meta_mkPProdFst___closed__3));
v___x_111_ = lean_string_append(v___x_109_, v___x_110_);
v___x_112_ = lean_expr_dbg_to_string(v_t_100_);
v___x_113_ = lean_string_append(v___x_111_, v___x_112_);
lean_dec_ref(v___x_112_);
v___x_114_ = l_mkPanicMessageWithDecl(v___x_103_, v___x_104_, v___x_105_, v___x_106_, v___x_113_);
lean_dec_ref(v___x_113_);
v___x_115_ = l_panic___at___00Lean_Meta_mkPProdFst_spec__0(v___x_114_);
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdFst___boxed(lean_object* v_t_129_, lean_object* v_e_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Lean_Meta_mkPProdFst(v_t_129_, v_e_130_);
lean_dec_ref(v_t_129_);
return v_res_131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPProdFstM(lean_object* v_e_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
lean_object* v___x_138_; 
lean_inc_ref(v_e_132_);
v___x_138_ = lean_infer_type(v_e_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
if (lean_ptr_tag(v___x_138_) == 0)
{
lean_object* v_a_139_; lean_object* v___x_140_; 
v_a_139_ = lean_ctor_get(v___x_138_, 0);
lean_inc(v_a_139_);
lean_dec_ref_known(v___x_138_, 1);
v___x_140_ = lean_whnf(v_a_139_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
if (lean_ptr_tag(v___x_140_) == 0)
{
lean_object* v_a_141_; lean_object* v___x_142_; uint8_t v_tag_143_; 
v_a_141_ = lean_ctor_get(v___x_140_, 0);
lean_inc(v_a_141_);
lean_dec_ref_known(v___x_140_, 1);
v___x_142_ = l_Lean_Meta_mkPProdFst(v_a_141_, v_e_132_);
lean_dec(v_a_141_);
v_tag_143_ = 0;
struct lean_results_1 _res = {v___x_142_, v_tag_143_};
return _res;
}
else
{
lean_dec_ref(v_e_132_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_140_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_140_);
lean_dec_ref(v___x_140_);
return _res;
}
}
else
{
lean_dec_ref(v_e_132_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_138_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_138_);
lean_dec_ref(v___x_138_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdFstM___boxed(lean_object* v_e_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
lean_object* v_res_150_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkPProdFstM(v_e_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_);
v_res_150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_150_, 0, _res.v0);
}
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
lean_dec(v_a_146_);
lean_dec_ref(v_a_145_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd(lean_object* v_t_153_){
_start:
{
lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_164_ = l_Lean_Expr_cleanupAnnotations(v_t_153_);
v___x_165_ = l_Lean_Expr_isApp(v___x_164_);
if (v___x_165_ == 0)
{
lean_dec_ref(v___x_164_);
goto v___jp_154_;
}
else
{
lean_object* v___x_166_; uint8_t v___x_167_; 
v___x_166_ = l_Lean_Expr_appFnCleanup___redArg(v___x_164_);
v___x_167_ = l_Lean_Expr_isApp(v___x_166_);
if (v___x_167_ == 0)
{
lean_dec_ref(v___x_166_);
lean_dec_ref(v___x_164_);
goto v___jp_154_;
}
else
{
lean_object* v_arg_168_; lean_object* v___x_169_; lean_object* v___x_170_; uint8_t v___x_171_; 
v_arg_168_ = lean_ctor_get(v___x_164_, 1);
lean_inc_ref(v_arg_168_);
lean_dec_ref(v___x_164_);
v___x_169_ = l_Lean_Expr_appFnCleanup___redArg(v___x_166_);
lean_dec_ref(v___x_166_);
v___x_170_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__3));
v___x_171_ = l_Lean_Expr_isConstOf(v___x_169_, v___x_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_172_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__1));
v___x_173_ = l_Lean_Expr_isConstOf(v___x_169_, v___x_172_);
lean_dec_ref(v___x_169_);
if (v___x_173_ == 0)
{
lean_dec_ref(v_arg_168_);
goto v___jp_154_;
}
else
{
return v_arg_168_;
}
}
else
{
lean_dec_ref(v___x_169_);
return v_arg_168_;
}
}
}
v___jp_154_:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_155_ = ((lean_object*)(l_Lean_Meta_mkPProdFst___closed__0));
v___x_156_ = ((lean_object*)(l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___closed__0));
v___x_157_ = lean_unsigned_to_nat(70u);
v___x_158_ = lean_unsigned_to_nat(9u);
v___x_159_ = ((lean_object*)(l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___closed__1));
v___x_160_ = lean_expr_dbg_to_string(v_t_153_);
v___x_161_ = lean_string_append(v___x_159_, v___x_160_);
lean_dec_ref(v___x_160_);
v___x_162_ = l_mkPanicMessageWithDecl(v___x_155_, v___x_156_, v___x_157_, v___x_158_, v___x_161_);
lean_dec_ref(v___x_161_);
v___x_163_ = l_panic___at___00Lean_Meta_mkPProdFst_spec__0(v___x_162_);
return v___x_163_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd___boxed(lean_object* v_t_174_){
_start:
{
lean_object* v_res_175_; 
v_res_175_ = l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd(v_t_174_);
lean_dec_ref(v_t_174_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdSnd(lean_object* v_t_178_, lean_object* v_e_179_){
_start:
{
lean_object* v___x_194_; uint8_t v___x_195_; 
v___x_194_ = l_Lean_Expr_cleanupAnnotations(v_t_178_);
v___x_195_ = l_Lean_Expr_isApp(v___x_194_);
if (v___x_195_ == 0)
{
lean_dec_ref(v___x_194_);
goto v___jp_180_;
}
else
{
lean_object* v___x_196_; uint8_t v___x_197_; 
v___x_196_ = l_Lean_Expr_appFnCleanup___redArg(v___x_194_);
lean_dec_ref(v___x_194_);
v___x_197_ = l_Lean_Expr_isApp(v___x_196_);
if (v___x_197_ == 0)
{
lean_dec_ref(v___x_196_);
goto v___jp_180_;
}
else
{
lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v___x_198_ = l_Lean_Expr_appFnCleanup___redArg(v___x_196_);
lean_dec_ref(v___x_196_);
v___x_199_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__3));
v___x_200_ = l_Lean_Expr_isConstOf(v___x_198_, v___x_199_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_201_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__1));
v___x_202_ = l_Lean_Expr_isConstOf(v___x_198_, v___x_201_);
lean_dec_ref(v___x_198_);
if (v___x_202_ == 0)
{
goto v___jp_180_;
}
else
{
lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_203_ = lean_unsigned_to_nat(1u);
v___x_204_ = l_Lean_Expr_proj___override(v___x_201_, v___x_203_, v_e_179_);
return v___x_204_;
}
}
else
{
lean_object* v___x_205_; lean_object* v___x_206_; 
lean_dec_ref(v___x_198_);
v___x_205_ = lean_unsigned_to_nat(1u);
v___x_206_ = l_Lean_Expr_proj___override(v___x_199_, v___x_205_, v_e_179_);
return v___x_206_;
}
}
}
v___jp_180_:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_181_ = ((lean_object*)(l_Lean_Meta_mkPProdFst___closed__0));
v___x_182_ = ((lean_object*)(l_Lean_Meta_mkPProdSnd___closed__0));
v___x_183_ = lean_unsigned_to_nat(77u);
v___x_184_ = lean_unsigned_to_nat(9u);
v___x_185_ = ((lean_object*)(l_Lean_Meta_mkPProdSnd___closed__1));
v___x_186_ = lean_expr_dbg_to_string(v_e_179_);
lean_dec_ref(v_e_179_);
v___x_187_ = lean_string_append(v___x_185_, v___x_186_);
lean_dec_ref(v___x_186_);
v___x_188_ = ((lean_object*)(l_Lean_Meta_mkPProdFst___closed__3));
v___x_189_ = lean_string_append(v___x_187_, v___x_188_);
v___x_190_ = lean_expr_dbg_to_string(v_t_178_);
v___x_191_ = lean_string_append(v___x_189_, v___x_190_);
lean_dec_ref(v___x_190_);
v___x_192_ = l_mkPanicMessageWithDecl(v___x_181_, v___x_182_, v___x_183_, v___x_184_, v___x_191_);
lean_dec_ref(v___x_191_);
v___x_193_ = l_panic___at___00Lean_Meta_mkPProdFst_spec__0(v___x_192_);
return v___x_193_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdSnd___boxed(lean_object* v_t_207_, lean_object* v_e_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l_Lean_Meta_mkPProdSnd(v_t_207_, v_e_208_);
lean_dec_ref(v_t_207_);
return v_res_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPProdSndM(lean_object* v_e_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_){
_start:
{
lean_object* v___x_216_; 
lean_inc_ref(v_e_210_);
v___x_216_ = lean_infer_type(v_e_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
if (lean_ptr_tag(v___x_216_) == 0)
{
lean_object* v_a_217_; lean_object* v___x_218_; 
v_a_217_ = lean_ctor_get(v___x_216_, 0);
lean_inc(v_a_217_);
lean_dec_ref_known(v___x_216_, 1);
v___x_218_ = lean_whnf(v_a_217_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
if (lean_ptr_tag(v___x_218_) == 0)
{
lean_object* v_a_219_; lean_object* v___x_220_; uint8_t v_tag_221_; 
v_a_219_ = lean_ctor_get(v___x_218_, 0);
lean_inc(v_a_219_);
lean_dec_ref_known(v___x_218_, 1);
v___x_220_ = l_Lean_Meta_mkPProdSnd(v_a_219_, v_e_210_);
lean_dec(v_a_219_);
v_tag_221_ = 0;
struct lean_results_1 _res = {v___x_220_, v_tag_221_};
return _res;
}
else
{
lean_dec_ref(v_e_210_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_218_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_218_);
lean_dec_ref(v___x_218_);
return _res;
}
}
else
{
lean_dec_ref(v_e_210_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_216_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_216_);
lean_dec_ref(v___x_216_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPProdSndM___boxed(lean_object* v_e_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_){
_start:
{
lean_object* v_res_228_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkPProdSndM(v_e_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_);
v_res_228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_228_, 0, _res.v0);
}
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
return v_res_228_;
}
}
static lean_object* _init_l_Lean_Meta_PProdN_genMk___redArg___closed__0(void){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = l_instMonadEIO___redArg();
return v___x_229_;
}
}
static lean_object* _init_l_Lean_Meta_PProdN_genMk___redArg___closed__1(void){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_230_ = lean_obj_once(&l_Lean_Meta_PProdN_genMk___redArg___closed__0, &l_Lean_Meta_PProdN_genMk___redArg___closed__0_once, _init_l_Lean_Meta_PProdN_genMk___redArg___closed__0);
v___x_231_ = l_StateRefT_x27_instMonad___redArg(v___x_230_);
return v___x_231_;
}
}
static lean_object* _init_l_Lean_Meta_PProdN_genMk___redArg___closed__9(void){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_239_ = ((lean_object*)(l_Lean_Meta_PProdN_genMk___redArg___closed__8));
v___x_240_ = lean_unsigned_to_nat(2u);
v___x_241_ = lean_unsigned_to_nat(90u);
v___x_242_ = ((lean_object*)(l_Lean_Meta_PProdN_genMk___redArg___closed__7));
v___x_243_ = ((lean_object*)(l_Lean_Meta_mkPProdFst___closed__0));
v___x_244_ = l_mkPanicMessageWithDecl(v___x_243_, v___x_242_, v___x_241_, v___x_240_, v___x_239_);
return v___x_244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_genMk___redArg(lean_object* v_inst_245_, lean_object* v_mk_246_, lean_object* v_xs_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_){
_start:
{
lean_object* v___x_253_; lean_object* v_toApplicative_254_; lean_object* v_toFunctor_255_; lean_object* v_toSeq_256_; lean_object* v_toSeqLeft_257_; lean_object* v_toSeqRight_258_; lean_object* v___f_259_; lean_object* v___f_260_; lean_object* v___f_261_; lean_object* v___f_262_; lean_object* v___x_263_; lean_object* v___f_264_; lean_object* v___f_265_; lean_object* v___f_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v_toApplicative_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_315_; 
v___x_253_ = lean_obj_once(&l_Lean_Meta_PProdN_genMk___redArg___closed__1, &l_Lean_Meta_PProdN_genMk___redArg___closed__1_once, _init_l_Lean_Meta_PProdN_genMk___redArg___closed__1);
v_toApplicative_254_ = lean_ctor_get(v___x_253_, 0);
v_toFunctor_255_ = lean_ctor_get(v_toApplicative_254_, 0);
v_toSeq_256_ = lean_ctor_get(v_toApplicative_254_, 2);
v_toSeqLeft_257_ = lean_ctor_get(v_toApplicative_254_, 3);
v_toSeqRight_258_ = lean_ctor_get(v_toApplicative_254_, 4);
v___f_259_ = ((lean_object*)(l_Lean_Meta_PProdN_genMk___redArg___closed__2));
v___f_260_ = ((lean_object*)(l_Lean_Meta_PProdN_genMk___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_255_, 2);
v___f_261_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_261_, 0, v_toFunctor_255_);
v___f_262_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_262_, 0, v_toFunctor_255_);
v___x_263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_263_, 0, v___f_261_);
lean_ctor_set(v___x_263_, 1, v___f_262_);
lean_inc(v_toSeqRight_258_);
v___f_264_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_264_, 0, v_toSeqRight_258_);
lean_inc(v_toSeqLeft_257_);
v___f_265_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_265_, 0, v_toSeqLeft_257_);
lean_inc(v_toSeq_256_);
v___f_266_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_266_, 0, v_toSeq_256_);
v___x_267_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_267_, 0, v___x_263_);
lean_ctor_set(v___x_267_, 1, v___f_259_);
lean_ctor_set(v___x_267_, 2, v___f_266_);
lean_ctor_set(v___x_267_, 3, v___f_265_);
lean_ctor_set(v___x_267_, 4, v___f_264_);
v___x_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_268_, 0, v___x_267_);
lean_ctor_set(v___x_268_, 1, v___f_260_);
v___x_269_ = l_StateRefT_x27_instMonad___redArg(v___x_268_);
v_toApplicative_270_ = lean_ctor_get(v___x_269_, 0);
v_isSharedCheck_315_ = !lean_is_exclusive(v___x_269_);
if (v_isSharedCheck_315_ == 0)
{
lean_object* v_unused_316_; 
v_unused_316_ = lean_ctor_get(v___x_269_, 1);
lean_dec(v_unused_316_);
v___x_272_ = v___x_269_;
v_isShared_273_ = v_isSharedCheck_315_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_toApplicative_270_);
lean_dec(v___x_269_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_315_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v_toFunctor_274_; lean_object* v_toSeq_275_; lean_object* v_toSeqLeft_276_; lean_object* v_toSeqRight_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_313_; 
v_toFunctor_274_ = lean_ctor_get(v_toApplicative_270_, 0);
v_toSeq_275_ = lean_ctor_get(v_toApplicative_270_, 2);
v_toSeqLeft_276_ = lean_ctor_get(v_toApplicative_270_, 3);
v_toSeqRight_277_ = lean_ctor_get(v_toApplicative_270_, 4);
v_isSharedCheck_313_ = !lean_is_exclusive(v_toApplicative_270_);
if (v_isSharedCheck_313_ == 0)
{
lean_object* v_unused_314_; 
v_unused_314_ = lean_ctor_get(v_toApplicative_270_, 1);
lean_dec(v_unused_314_);
v___x_279_ = v_toApplicative_270_;
v_isShared_280_ = v_isSharedCheck_313_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_toSeqRight_277_);
lean_inc(v_toSeqLeft_276_);
lean_inc(v_toSeq_275_);
lean_inc(v_toFunctor_274_);
lean_dec(v_toApplicative_270_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_313_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___f_281_; lean_object* v___f_282_; lean_object* v___f_283_; lean_object* v___f_284_; lean_object* v___x_285_; lean_object* v___f_286_; lean_object* v___f_287_; lean_object* v___f_288_; lean_object* v___x_290_; 
v___f_281_ = ((lean_object*)(l_Lean_Meta_PProdN_genMk___redArg___closed__4));
v___f_282_ = ((lean_object*)(l_Lean_Meta_PProdN_genMk___redArg___closed__5));
lean_inc_ref(v_toFunctor_274_);
v___f_283_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_283_, 0, v_toFunctor_274_);
v___f_284_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_284_, 0, v_toFunctor_274_);
v___x_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_285_, 0, v___f_283_);
lean_ctor_set(v___x_285_, 1, v___f_284_);
v___f_286_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_286_, 0, v_toSeqRight_277_);
v___f_287_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_287_, 0, v_toSeqLeft_276_);
v___f_288_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_288_, 0, v_toSeq_275_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v___f_286_);
lean_ctor_set(v___x_279_, 3, v___f_287_);
lean_ctor_set(v___x_279_, 2, v___f_288_);
lean_ctor_set(v___x_279_, 1, v___f_281_);
lean_ctor_set(v___x_279_, 0, v___x_285_);
v___x_290_ = v___x_279_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v___f_281_);
lean_ctor_set(v_reuseFailAlloc_312_, 2, v___f_288_);
lean_ctor_set(v_reuseFailAlloc_312_, 3, v___f_287_);
lean_ctor_set(v_reuseFailAlloc_312_, 4, v___f_286_);
v___x_290_ = v_reuseFailAlloc_312_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
lean_object* v___x_292_; 
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 1, v___f_282_);
lean_ctor_set(v___x_272_, 0, v___x_290_);
v___x_292_ = v___x_272_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v___f_282_);
v___x_292_ = v_reuseFailAlloc_311_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_293_ = lean_array_get_size(v_xs_247_);
v___x_294_ = lean_unsigned_to_nat(0u);
v___x_295_ = lean_nat_dec_eq(v___x_293_, v___x_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_296_ = lean_unsigned_to_nat(1u);
v___x_297_ = lean_nat_sub(v___x_293_, v___x_296_);
v___x_298_ = lean_array_get(v_inst_245_, v_xs_247_, v___x_297_);
lean_dec(v___x_297_);
v___x_299_ = lean_array_pop(v_xs_247_);
v___x_300_ = lean_array_get_size(v___x_299_);
v___x_301_ = lean_nat_dec_lt(v___x_294_, v___x_300_);
if (v___x_301_ == 0)
{
uint8_t v_tag_302_; 
lean_dec_ref(v___x_299_);
lean_dec_ref(v___x_292_);
lean_dec_ref(v_mk_246_);
v_tag_302_ = 0;
struct lean_results_1 _res = {v___x_298_, v_tag_302_};
return _res;
}
else
{
size_t v___x_303_; size_t v___x_304_; lean_object* v___x_221__overap_305_; lean_object* v___x_306_; 
v___x_303_ = lean_usize_of_nat(v___x_300_);
v___x_304_ = ((size_t)0ULL);
v___x_221__overap_305_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_292_, v_mk_246_, v___x_299_, v___x_303_, v___x_304_, v___x_298_);
lean_inc(v_a_251_);
lean_inc_ref(v_a_250_);
lean_inc(v_a_249_);
lean_inc_ref(v_a_248_);
v___x_306_ = lean_apply_5(v___x_221__overap_305_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_306_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_306_);
lean_dec_ref(v___x_306_);
return _res;
}
}
else
{
lean_object* v___f_307_; lean_object* v___x_308_; lean_object* v___x_266__overap_309_; lean_object* v___x_310_; 
lean_dec_ref(v___x_292_);
lean_dec_ref(v_xs_247_);
lean_dec_ref(v_mk_246_);
v___f_307_ = ((lean_object*)(l_Lean_Meta_PProdN_genMk___redArg___closed__6));
v___x_308_ = lean_obj_once(&l_Lean_Meta_PProdN_genMk___redArg___closed__9, &l_Lean_Meta_PProdN_genMk___redArg___closed__9_once, _init_l_Lean_Meta_PProdN_genMk___redArg___closed__9);
v___x_266__overap_309_ = l_panic___redArg(v___f_307_, v___x_308_);
lean_inc(v_a_251_);
lean_inc_ref(v_a_250_);
lean_inc(v_a_249_);
lean_inc_ref(v_a_248_);
v___x_310_ = lean_apply_5(v___x_266__overap_309_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_310_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_310_);
lean_dec_ref(v___x_310_);
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_genMk___redArg___boxed(lean_object* v_inst_317_, lean_object* v_mk_318_, lean_object* v_xs_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_genMk___redArg(v_inst_317_, v_mk_318_, v_xs_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
lean_dec(v_a_321_);
lean_dec_ref(v_a_320_);
lean_dec(v_inst_317_);
return v_res_325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_genMk(lean_object* v_00_u03b1_326_, lean_object* v_inst_327_, lean_object* v_mk_328_, lean_object* v_xs_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_){
_start:
{
return l_Lean_Meta_PProdN_genMk___redArg(v_inst_327_, v_mk_328_, v_xs_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_genMk___boxed(lean_object* v_00_u03b1_337_, lean_object* v_inst_338_, lean_object* v_mk_339_, lean_object* v_xs_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_){
_start:
{
lean_object* v_res_346_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_genMk(v_00_u03b1_337_, v_inst_338_, v_mk_339_, v_xs_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_);
v_res_346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_346_, 0, _res.v0);
}
lean_dec(v_a_344_);
lean_dec_ref(v_a_343_);
lean_dec(v_a_342_);
lean_dec_ref(v_a_341_);
lean_dec(v_inst_338_);
return v_res_346_;
}
}
static lean_object* _init_l_Lean_Meta_PProdN_pack___closed__5(void){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_354_ = lean_box(0);
v___x_355_ = ((lean_object*)(l_Lean_Meta_PProdN_pack___closed__4));
v___x_356_ = l_Lean_Expr_const___override(v___x_355_, v___x_354_);
return v___x_356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_pack(lean_object* v_lvl_357_, lean_object* v_xs_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_364_ = lean_array_get_size(v_xs_358_);
v___x_365_ = lean_unsigned_to_nat(0u);
v___x_366_ = lean_nat_dec_eq(v___x_364_, v___x_365_);
if (v___x_366_ == 0)
{
lean_object* v___x_367_; lean_object* v___x_368_; 
lean_dec(v_lvl_357_);
v___x_367_ = l_Lean_instInhabitedExpr;
v___x_368_ = ((lean_object*)(l_Lean_Meta_PProdN_pack___closed__0));
return l_Lean_Meta_PProdN_genMk___redArg(v___x_367_, v___x_368_, v_xs_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_);
}
else
{
uint8_t v___x_371_; 
lean_dec_ref(v_xs_358_);
v___x_371_ = l_Lean_Level_isAlwaysZero(v_lvl_357_);
if (v___x_371_ == 0)
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v_tag_376_; 
v___x_372_ = ((lean_object*)(l_Lean_Meta_PProdN_pack___closed__2));
v___x_373_ = lean_box(0);
v___x_374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_374_, 0, v_lvl_357_);
lean_ctor_set(v___x_374_, 1, v___x_373_);
v___x_375_ = l_Lean_Expr_const___override(v___x_372_, v___x_374_);
v_tag_376_ = 0;
struct lean_results_1 _res = {v___x_375_, v_tag_376_};
return _res;
}
else
{
lean_object* v___x_377_; uint8_t v_tag_378_; 
lean_dec(v_lvl_357_);
v___x_377_ = lean_obj_once(&l_Lean_Meta_PProdN_pack___closed__5, &l_Lean_Meta_PProdN_pack___closed__5_once, _init_l_Lean_Meta_PProdN_pack___closed__5);
v_tag_378_ = 0;
struct lean_results_1 _res = {v___x_377_, v_tag_378_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_pack___boxed(lean_object* v_lvl_379_, lean_object* v_xs_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_pack(v_lvl_379_, v_xs_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v_a_384_);
lean_dec_ref(v_a_383_);
lean_dec(v_a_382_);
lean_dec_ref(v_a_381_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go___redArg(lean_object* v_e_387_, lean_object* v_remaining_388_, lean_object* v_acc_389_){
_start:
{
lean_object* v___x_394_; uint8_t v___x_395_; 
v___x_394_ = lean_unsigned_to_nat(0u);
v___x_395_ = lean_nat_dec_eq(v_remaining_388_, v___x_394_);
if (v___x_395_ == 0)
{
if (lean_ptr_tag(v_e_387_) == 5)
{
lean_object* v_fn_396_; 
v_fn_396_ = lean_ctor_get(v_e_387_, 0);
if (lean_ptr_tag(v_fn_396_) == 5)
{
lean_object* v_fn_397_; 
v_fn_397_ = lean_ctor_get(v_fn_396_, 0);
if (lean_ptr_tag(v_fn_397_) == 4)
{
lean_object* v_declName_398_; 
v_declName_398_ = lean_ctor_get(v_fn_397_, 0);
if (lean_obj_tag(v_declName_398_) == 1)
{
lean_object* v_pre_399_; 
v_pre_399_ = lean_ctor_get(v_declName_398_, 0);
if (lean_obj_tag(v_pre_399_) == 0)
{
lean_object* v_arg_400_; lean_object* v_arg_401_; lean_object* v_str_402_; lean_object* v___x_403_; uint8_t v___x_404_; 
v_arg_400_ = lean_ctor_get(v_e_387_, 1);
v_arg_401_ = lean_ctor_get(v_fn_396_, 1);
v_str_402_ = lean_ctor_get(v_declName_398_, 1);
v___x_403_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__0));
v___x_404_ = lean_string_dec_eq(v_str_402_, v___x_403_);
if (v___x_404_ == 0)
{
lean_dec(v_remaining_388_);
goto v___jp_391_;
}
else
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
lean_inc_ref(v_arg_401_);
lean_inc_ref(v_arg_400_);
lean_dec_ref_known(v_e_387_, 2);
v___x_405_ = lean_unsigned_to_nat(1u);
v___x_406_ = lean_nat_sub(v_remaining_388_, v___x_405_);
lean_dec(v_remaining_388_);
v___x_407_ = lean_array_push(v_acc_389_, v_arg_401_);
v_e_387_ = v_arg_400_;
v_remaining_388_ = v___x_406_;
v_acc_389_ = v___x_407_;
goto _start;
}
}
else
{
lean_dec(v_remaining_388_);
goto v___jp_391_;
}
}
else
{
lean_dec(v_remaining_388_);
goto v___jp_391_;
}
}
else
{
lean_dec(v_remaining_388_);
goto v___jp_391_;
}
}
else
{
lean_dec(v_remaining_388_);
goto v___jp_391_;
}
}
else
{
lean_dec(v_remaining_388_);
goto v___jp_391_;
}
}
else
{
uint8_t v_tag_410_; 
lean_dec(v_remaining_388_);
lean_dec_ref(v_e_387_);
v_tag_410_ = 0;
struct lean_results_1 _res = {v_acc_389_, v_tag_410_};
return _res;
}
v___jp_391_:
{
lean_object* v___x_392_; uint8_t v_tag_393_; 
v___x_392_ = lean_array_push(v_acc_389_, v_e_387_);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go___redArg___boxed(lean_object* v_e_411_, lean_object* v_remaining_412_, lean_object* v_acc_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go___redArg(v_e_411_, v_remaining_412_, v_acc_413_);
v_res_415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_415_, 0, _res.v0);
}
return v_res_415_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go(lean_object* v_e_416_, lean_object* v_remaining_417_, lean_object* v_acc_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_){
_start:
{
return l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go___redArg(v_e_416_, v_remaining_417_, v_acc_418_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go___boxed(lean_object* v_e_426_, lean_object* v_remaining_427_, lean_object* v_acc_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_){
_start:
{
lean_object* v_res_434_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go(v_e_426_, v_remaining_427_, v_acc_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_);
v_res_434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_434_, 0, _res.v0);
}
lean_dec(v_a_432_);
lean_dec_ref(v_a_431_);
lean_dec(v_a_430_);
lean_dec_ref(v_a_429_);
return v_res_434_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_unpack___redArg(lean_object* v_e_437_, lean_object* v_n_438_){
_start:
{
if (lean_ptr_tag(v_e_437_) == 4)
{
lean_object* v_declName_447_; 
v_declName_447_ = lean_ctor_get(v_e_437_, 0);
if (lean_obj_tag(v_declName_447_) == 1)
{
lean_object* v_pre_448_; 
v_pre_448_ = lean_ctor_get(v_declName_447_, 0);
if (lean_obj_tag(v_pre_448_) == 0)
{
lean_object* v_str_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v_str_449_ = lean_ctor_get(v_declName_447_, 1);
v___x_450_ = ((lean_object*)(l_Lean_Meta_PProdN_pack___closed__3));
v___x_451_ = lean_string_dec_eq(v_str_449_, v___x_450_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; uint8_t v___x_453_; 
v___x_452_ = ((lean_object*)(l_Lean_Meta_PProdN_pack___closed__1));
v___x_453_ = lean_string_dec_eq(v_str_449_, v___x_452_);
if (v___x_453_ == 0)
{
goto v___jp_440_;
}
else
{
lean_dec_ref_known(v_e_437_, 2);
lean_dec(v_n_438_);
goto v___jp_444_;
}
}
else
{
lean_dec_ref_known(v_e_437_, 2);
lean_dec(v_n_438_);
goto v___jp_444_;
}
}
else
{
goto v___jp_440_;
}
}
else
{
goto v___jp_440_;
}
}
else
{
goto v___jp_440_;
}
v___jp_440_:
{
lean_object* v___x_441_; 
v___x_441_ = ((lean_object*)(l_Lean_Meta_PProdN_unpack___redArg___closed__0));
return l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_unpack_go___redArg(v_e_437_, v_n_438_, v___x_441_);
}
v___jp_444_:
{
lean_object* v___x_445_; uint8_t v_tag_446_; 
v___x_445_ = ((lean_object*)(l_Lean_Meta_PProdN_unpack___redArg___closed__0));
v_tag_446_ = 0;
struct lean_results_1 _res = {v___x_445_, v_tag_446_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_unpack___redArg___boxed(lean_object* v_e_454_, lean_object* v_n_455_, lean_object* v_a_456_){
_start:
{
lean_object* v_res_457_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_unpack___redArg(v_e_454_, v_n_455_);
v_res_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_457_, 0, _res.v0);
}
return v_res_457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_unpack(lean_object* v_e_458_, lean_object* v_n_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_){
_start:
{
return l_Lean_Meta_PProdN_unpack___redArg(v_e_458_, v_n_459_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_unpack___boxed(lean_object* v_e_467_, lean_object* v_n_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_){
_start:
{
lean_object* v_res_474_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_unpack(v_e_467_, v_n_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_);
v_res_474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_474_, 0, _res.v0);
}
lean_dec(v_a_472_);
lean_dec_ref(v_a_471_);
lean_dec(v_a_470_);
lean_dec_ref(v_a_469_);
return v_res_474_;
}
}
static lean_object* _init_l_Lean_Meta_PProdN_mk___closed__4(void){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_483_ = lean_box(0);
v___x_484_ = ((lean_object*)(l_Lean_Meta_PProdN_mk___closed__3));
v___x_485_ = l_Lean_Expr_const___override(v___x_484_, v___x_483_);
return v___x_485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_mk(lean_object* v_lvl_486_, lean_object* v_xs_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v___x_495_; 
v___x_493_ = lean_array_get_size(v_xs_487_);
v___x_494_ = lean_unsigned_to_nat(0u);
v___x_495_ = lean_nat_dec_eq(v___x_493_, v___x_494_);
if (v___x_495_ == 0)
{
lean_object* v___x_496_; lean_object* v___x_497_; 
lean_dec(v_lvl_486_);
v___x_496_ = l_Lean_instInhabitedExpr;
v___x_497_ = ((lean_object*)(l_Lean_Meta_PProdN_mk___closed__0));
return l_Lean_Meta_PProdN_genMk___redArg(v___x_496_, v___x_497_, v_xs_487_, v_a_488_, v_a_489_, v_a_490_, v_a_491_);
}
else
{
uint8_t v___x_500_; 
lean_dec_ref(v_xs_487_);
v___x_500_ = l_Lean_Level_isAlwaysZero(v_lvl_486_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v_tag_505_; 
v___x_501_ = ((lean_object*)(l_Lean_Meta_PProdN_mk___closed__2));
v___x_502_ = lean_box(0);
v___x_503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_503_, 0, v_lvl_486_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
v___x_504_ = l_Lean_Expr_const___override(v___x_501_, v___x_503_);
v_tag_505_ = 0;
struct lean_results_1 _res = {v___x_504_, v_tag_505_};
return _res;
}
else
{
lean_object* v___x_506_; uint8_t v_tag_507_; 
lean_dec(v_lvl_486_);
v___x_506_ = lean_obj_once(&l_Lean_Meta_PProdN_mk___closed__4, &l_Lean_Meta_PProdN_mk___closed__4_once, _init_l_Lean_Meta_PProdN_mk___closed__4);
v_tag_507_ = 0;
struct lean_results_1 _res = {v___x_506_, v_tag_507_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_mk___boxed(lean_object* v_lvl_508_, lean_object* v_xs_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_){
_start:
{
lean_object* v_res_515_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_mk(v_lvl_508_, v_xs_509_, v_a_510_, v_a_511_, v_a_512_, v_a_513_);
v_res_515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_515_, 0, _res.v0);
}
lean_dec(v_a_513_);
lean_dec_ref(v_a_512_);
lean_dec(v_a_511_);
lean_dec_ref(v_a_510_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0___redArg(lean_object* v_upperBound_516_, lean_object* v_a_517_, lean_object* v_b_518_){
_start:
{
uint8_t v___x_519_; 
v___x_519_ = lean_nat_dec_lt(v_a_517_, v_upperBound_516_);
if (v___x_519_ == 0)
{
lean_dec(v_a_517_);
return v_b_518_;
}
else
{
lean_object* v_fst_520_; lean_object* v_snd_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_533_; 
v_fst_520_ = lean_ctor_get(v_b_518_, 0);
v_snd_521_ = lean_ctor_get(v_b_518_, 1);
v_isSharedCheck_533_ = !lean_is_exclusive(v_b_518_);
if (v_isSharedCheck_533_ == 0)
{
v___x_523_ = v_b_518_;
v_isShared_524_ = v_isSharedCheck_533_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_snd_521_);
lean_inc(v_fst_520_);
lean_dec(v_b_518_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_533_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_528_; 
v___x_525_ = l_Lean_Meta_mkPProdSnd(v_fst_520_, v_snd_521_);
v___x_526_ = l___private_Lean_Meta_PProdN_0__Lean_Meta_mkTypeSnd(v_fst_520_);
lean_dec(v_fst_520_);
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 1, v___x_525_);
lean_ctor_set(v___x_523_, 0, v___x_526_);
v___x_528_ = v___x_523_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v___x_526_);
lean_ctor_set(v_reuseFailAlloc_532_, 1, v___x_525_);
v___x_528_ = v_reuseFailAlloc_532_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
lean_object* v___x_529_; lean_object* v___x_530_; 
v___x_529_ = lean_unsigned_to_nat(1u);
v___x_530_ = lean_nat_add(v_a_517_, v___x_529_);
lean_dec(v_a_517_);
v_a_517_ = v___x_530_;
v_b_518_ = v___x_528_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0___redArg___boxed(lean_object* v_upperBound_534_, lean_object* v_a_535_, lean_object* v_b_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0___redArg(v_upperBound_534_, v_a_535_, v_b_536_);
lean_dec(v_upperBound_534_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_proj(lean_object* v_n_538_, lean_object* v_i_539_, lean_object* v_t_540_, lean_object* v_e_541_){
_start:
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v_fst_545_; lean_object* v_snd_546_; lean_object* v___x_547_; lean_object* v___x_548_; uint8_t v___x_549_; 
v___x_542_ = lean_unsigned_to_nat(0u);
v___x_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_543_, 0, v_t_540_);
lean_ctor_set(v___x_543_, 1, v_e_541_);
v___x_544_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0___redArg(v_i_539_, v___x_542_, v___x_543_);
v_fst_545_ = lean_ctor_get(v___x_544_, 0);
lean_inc(v_fst_545_);
v_snd_546_ = lean_ctor_get(v___x_544_, 1);
lean_inc(v_snd_546_);
lean_dec_ref(v___x_544_);
v___x_547_ = lean_unsigned_to_nat(1u);
v___x_548_ = lean_nat_add(v_i_539_, v___x_547_);
v___x_549_ = lean_nat_dec_lt(v___x_548_, v_n_538_);
lean_dec(v___x_548_);
if (v___x_549_ == 0)
{
lean_dec(v_fst_545_);
return v_snd_546_;
}
else
{
lean_object* v___x_550_; 
v___x_550_ = l_Lean_Meta_mkPProdFst(v_fst_545_, v_snd_546_);
lean_dec(v_fst_545_);
return v___x_550_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_proj___boxed(lean_object* v_n_551_, lean_object* v_i_552_, lean_object* v_t_553_, lean_object* v_e_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l_Lean_Meta_PProdN_proj(v_n_551_, v_i_552_, v_t_553_, v_e_554_);
lean_dec(v_i_552_);
lean_dec(v_n_551_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0(lean_object* v_upperBound_556_, lean_object* v_inst_557_, lean_object* v_R_558_, lean_object* v_a_559_, lean_object* v_b_560_, lean_object* v_c_561_){
_start:
{
lean_object* v___x_562_; 
v___x_562_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0___redArg(v_upperBound_556_, v_a_559_, v_b_560_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0___boxed(lean_object* v_upperBound_563_, lean_object* v_inst_564_, lean_object* v_R_565_, lean_object* v_a_566_, lean_object* v_b_567_, lean_object* v_c_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_proj_spec__0(v_upperBound_563_, v_inst_564_, v_R_565_, v_a_566_, v_b_567_, v_c_568_);
lean_dec(v_upperBound_563_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_projs___lam__0(lean_object* v_n_570_, lean_object* v_t_571_, lean_object* v_e_572_, lean_object* v_i_573_){
_start:
{
lean_object* v___x_574_; 
v___x_574_ = l_Lean_Meta_PProdN_proj(v_n_570_, v_i_573_, v_t_571_, v_e_572_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_projs___lam__0___boxed(lean_object* v_n_575_, lean_object* v_t_576_, lean_object* v_e_577_, lean_object* v_i_578_){
_start:
{
lean_object* v_res_579_; 
v_res_579_ = l_Lean_Meta_PProdN_projs___lam__0(v_n_575_, v_t_576_, v_e_577_, v_i_578_);
lean_dec(v_i_578_);
lean_dec(v_n_575_);
return v_res_579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_projs(lean_object* v_n_580_, lean_object* v_t_581_, lean_object* v_e_582_){
_start:
{
lean_object* v___f_583_; lean_object* v___x_584_; 
lean_inc(v_n_580_);
v___f_583_ = lean_alloc_closure((void*)(l_Lean_Meta_PProdN_projs___lam__0___boxed), 4, 3);
lean_closure_set(v___f_583_, 0, v_n_580_);
lean_closure_set(v___f_583_, 1, v_t_581_);
lean_closure_set(v___f_583_, 2, v_e_582_);
v___x_584_ = l_Array_ofFn___redArg(v_n_580_, v___f_583_);
return v___x_584_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0___redArg(lean_object* v_upperBound_585_, lean_object* v_a_586_, lean_object* v_b_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_){
_start:
{
uint8_t v___x_593_; 
v___x_593_ = lean_nat_dec_lt(v_a_586_, v_upperBound_585_);
if (v___x_593_ == 0)
{
uint8_t v_tag_594_; 
lean_dec(v_a_586_);
v_tag_594_ = 0;
struct lean_results_1 _res = {v_b_587_, v_tag_594_};
return _res;
}
else
{
lean_object* v___y_595_; uint8_t v___y_596_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkPProdSndM(v_b_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_);
v___y_595_ = _res.v0;
v___y_596_ = _res.v1;
}
if (v___y_596_ == 0)
{
lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_597_ = lean_unsigned_to_nat(1u);
v___x_598_ = lean_nat_add(v_a_586_, v___x_597_);
lean_dec(v_a_586_);
v_a_586_ = v___x_598_;
v_b_587_ = v___y_595_;
goto _start;
}
else
{
lean_dec(v_a_586_);
struct lean_results_1 _res = {v___y_595_, v___y_596_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0___redArg___boxed(lean_object* v_upperBound_601_, lean_object* v_a_602_, lean_object* v_b_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
lean_object* v_res_609_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0___redArg(v_upperBound_601_, v_a_602_, v_b_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v_upperBound_601_);
return v_res_609_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_projM(lean_object* v_n_610_, lean_object* v_i_611_, lean_object* v_e_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_){
_start:
{
lean_object* v___x_618_; lean_object* v___y_619_; uint8_t v___y_620_; 
v___x_618_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0___redArg(v_i_611_, v___x_618_, v_e_612_, v_a_613_, v_a_614_, v_a_615_, v_a_616_);
v___y_619_ = _res.v0;
v___y_620_ = _res.v1;
}
if (v___y_620_ == 0)
{
lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_621_ = lean_unsigned_to_nat(1u);
v___x_622_ = lean_nat_add(v_i_611_, v___x_621_);
v___x_623_ = lean_nat_dec_lt(v___x_622_, v_n_610_);
lean_dec(v___x_622_);
if (v___x_623_ == 0)
{
struct lean_results_1 _res = {v___y_619_, v___y_620_};
return _res;
}
else
{
return l_Lean_Meta_mkPProdFstM(v___y_619_, v_a_613_, v_a_614_, v_a_615_, v_a_616_);
}
}
else
{
struct lean_results_1 _res = {v___y_619_, v___y_620_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_projM___boxed(lean_object* v_n_626_, lean_object* v_i_627_, lean_object* v_e_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_){
_start:
{
lean_object* v_res_634_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_projM(v_n_626_, v_i_627_, v_e_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_);
v_res_634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_634_, 0, _res.v0);
}
lean_dec(v_a_632_);
lean_dec_ref(v_a_631_);
lean_dec(v_a_630_);
lean_dec_ref(v_a_629_);
lean_dec(v_i_627_);
lean_dec(v_n_626_);
return v_res_634_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0(lean_object* v_upperBound_635_, lean_object* v_inst_636_, lean_object* v_R_637_, lean_object* v_a_638_, lean_object* v_b_639_, lean_object* v_c_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0___redArg(v_upperBound_635_, v_a_638_, v_b_639_, v___y_641_, v___y_642_, v___y_643_, v___y_644_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0___boxed(lean_object* v_upperBound_648_, lean_object* v_inst_649_, lean_object* v_R_650_, lean_object* v_a_651_, lean_object* v_b_652_, lean_object* v_c_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_){
_start:
{
lean_object* v_res_659_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_PProdN_projM_spec__0(v_upperBound_648_, v_inst_649_, v_R_650_, v_a_651_, v_b_652_, v_c_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_);
v_res_659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_659_, 0, _res.v0);
}
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec(v_upperBound_648_);
return v_res_659_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_PProdN_packLambdas_spec__0(lean_object* v_msg_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_){
_start:
{
lean_object* v___f_666_; lean_object* v___x_246__overap_667_; lean_object* v___x_668_; 
v___f_666_ = ((lean_object*)(l_Lean_Meta_PProdN_genMk___redArg___closed__6));
v___x_246__overap_667_ = lean_panic_fn_borrowed(v___f_666_, v_msg_660_);
lean_inc(v___y_664_);
lean_inc_ref(v___y_663_);
lean_inc(v___y_662_);
lean_inc_ref(v___y_661_);
v___x_668_ = lean_apply_5(v___x_246__overap_667_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_668_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_668_);
lean_dec_ref(v___x_668_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_PProdN_packLambdas_spec__0___boxed(lean_object* v_msg_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_){
_start:
{
lean_object* v_res_675_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_PProdN_packLambdas_spec__0(v_msg_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v_res_675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_675_, 0, _res.v0);
}
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
return v_res_675_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg___lam__0(lean_object* v_k_676_, lean_object* v_b_677_, lean_object* v_c_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_){
_start:
{
lean_object* v___x_684_; 
lean_inc(v___y_682_);
lean_inc_ref(v___y_681_);
lean_inc(v___y_680_);
lean_inc_ref(v___y_679_);
v___x_684_ = lean_apply_7(v_k_676_, v_b_677_, v_c_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_684_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_684_);
lean_dec_ref(v___x_684_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg___lam__0___boxed(lean_object* v_k_685_, lean_object* v_b_686_, lean_object* v_c_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_){
_start:
{
lean_object* v_res_693_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg___lam__0(v_k_685_, v_b_686_, v_c_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_);
v_res_693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_693_, 0, _res.v0);
}
lean_dec(v___y_691_);
lean_dec_ref(v___y_690_);
lean_dec(v___y_689_);
lean_dec_ref(v___y_688_);
return v_res_693_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg(lean_object* v_type_694_, lean_object* v_k_695_, uint8_t v_cleanupAnnotations_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_){
_start:
{
lean_object* v___f_702_; uint8_t v___x_703_; lean_object* v___x_704_; lean_object* v___y_705_; uint8_t v___y_706_; 
v___f_702_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_702_, 0, v_k_695_);
v___x_703_ = 0;
v___x_704_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_703_, v___x_704_, v_type_694_, v___f_702_, v_cleanupAnnotations_696_, v___x_703_, v___y_697_, v___y_698_, v___y_699_, v___y_700_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
uint8_t v_tag_707_; 
v_tag_707_ = 0;
struct lean_results_1 _res = {v___y_705_, v_tag_707_};
return _res;
}
else
{
uint8_t v_tag_708_; 
v_tag_708_ = 1;
struct lean_results_1 _res = {v___y_705_, v_tag_708_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg___boxed(lean_object* v_type_709_, lean_object* v_k_710_, lean_object* v_cleanupAnnotations_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_717_; lean_object* v_res_718_; 
v_cleanupAnnotations_boxed_717_ = lean_unbox(v_cleanupAnnotations_711_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg(v_type_709_, v_k_710_, v_cleanupAnnotations_boxed_717_, v___y_712_, v___y_713_, v___y_714_, v___y_715_);
v_res_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_718_, 0, _res.v0);
}
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
return v_res_718_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2(lean_object* v_00_u03b1_719_, lean_object* v_type_720_, lean_object* v_k_721_, uint8_t v_cleanupAnnotations_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg(v_type_720_, v_k_721_, v_cleanupAnnotations_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___boxed(lean_object* v_00_u03b1_730_, lean_object* v_type_731_, lean_object* v_k_732_, lean_object* v_cleanupAnnotations_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_739_; lean_object* v_res_740_; 
v_cleanupAnnotations_boxed_739_ = lean_unbox(v_cleanupAnnotations_733_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2(v_00_u03b1_730_, v_type_731_, v_k_732_, v_cleanupAnnotations_boxed_739_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v_res_740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_740_, 0, _res.v0);
}
lean_dec(v___y_737_);
lean_dec_ref(v___y_736_);
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_PProdN_packLambdas_spec__1(lean_object* v_xs_741_, size_t v_sz_742_, size_t v_i_743_, lean_object* v_bs_744_){
_start:
{
uint8_t v___x_745_; 
v___x_745_ = lean_usize_dec_lt(v_i_743_, v_sz_742_);
if (v___x_745_ == 0)
{
lean_dec_ref(v_xs_741_);
return v_bs_744_;
}
else
{
lean_object* v_v_746_; lean_object* v___x_747_; lean_object* v_bs_x27_748_; lean_object* v___x_749_; size_t v___x_750_; size_t v___x_751_; lean_object* v___x_752_; 
v_v_746_ = lean_array_uget(v_bs_744_, v_i_743_);
v___x_747_ = lean_unsigned_to_nat(0u);
v_bs_x27_748_ = lean_array_uset(v_bs_744_, v_i_743_, v___x_747_);
lean_inc_ref(v_xs_741_);
v___x_749_ = l_Lean_Expr_beta(v_v_746_, v_xs_741_);
v___x_750_ = ((size_t)1ULL);
v___x_751_ = lean_usize_add(v_i_743_, v___x_750_);
v___x_752_ = lean_array_uset(v_bs_x27_748_, v_i_743_, v___x_749_);
v_i_743_ = v___x_751_;
v_bs_744_ = v___x_752_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_PProdN_packLambdas_spec__1___boxed(lean_object* v_xs_754_, lean_object* v_sz_755_, lean_object* v_i_756_, lean_object* v_bs_757_){
_start:
{
size_t v_sz_boxed_758_; size_t v_i_boxed_759_; lean_object* v_res_760_; 
v_sz_boxed_758_ = lean_unbox_usize(v_sz_755_);
lean_dec(v_sz_755_);
v_i_boxed_759_ = lean_unbox_usize(v_i_756_);
lean_dec(v_i_756_);
v_res_760_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_PProdN_packLambdas_spec__1(v_xs_754_, v_sz_boxed_758_, v_i_boxed_759_, v_bs_757_);
return v_res_760_;
}
}
static lean_object* _init_l_Lean_Meta_PProdN_packLambdas___lam__0___closed__2(void){
_start:
{
lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_763_ = ((lean_object*)(l_Lean_Meta_PProdN_packLambdas___lam__0___closed__1));
v___x_764_ = lean_unsigned_to_nat(4u);
v___x_765_ = lean_unsigned_to_nat(175u);
v___x_766_ = ((lean_object*)(l_Lean_Meta_PProdN_packLambdas___lam__0___closed__0));
v___x_767_ = ((lean_object*)(l_Lean_Meta_mkPProdFst___closed__0));
v___x_768_ = l_mkPanicMessageWithDecl(v___x_767_, v___x_766_, v___x_765_, v___x_764_, v___x_763_);
return v___x_768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_packLambdas___lam__0(lean_object* v_es_769_, uint8_t v___x_770_, lean_object* v_xs_771_, lean_object* v_sort_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
uint8_t v___x_778_; 
v___x_778_ = l_Lean_Expr_isSort(v_sort_772_);
if (v___x_778_ == 0)
{
lean_object* v___x_779_; 
lean_dec_ref(v_xs_771_);
lean_dec_ref(v_es_769_);
v___x_779_ = lean_obj_once(&l_Lean_Meta_PProdN_packLambdas___lam__0___closed__2, &l_Lean_Meta_PProdN_packLambdas___lam__0___closed__2_once, _init_l_Lean_Meta_PProdN_packLambdas___lam__0___closed__2);
return l_panic___at___00Lean_Meta_PProdN_packLambdas_spec__0(v___x_779_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
}
else
{
size_t v_sz_782_; size_t v___x_783_; lean_object* v_es_x27_784_; lean_object* v___x_785_; lean_object* v___y_786_; uint8_t v___y_787_; 
v_sz_782_ = lean_array_size(v_es_769_);
v___x_783_ = ((size_t)0ULL);
lean_inc_ref(v_xs_771_);
v_es_x27_784_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_PProdN_packLambdas_spec__1(v_xs_771_, v_sz_782_, v___x_783_, v_es_769_);
v___x_785_ = l_Lean_Expr_sortLevel_x21(v_sort_772_);
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_pack(v___x_785_, v_es_x27_784_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
v___y_786_ = _res.v0;
v___y_787_ = _res.v1;
}
if (v___y_787_ == 0)
{
uint8_t v___x_788_; lean_object* v___y_789_; uint8_t v___y_790_; 
v___x_788_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_771_, v___y_786_, v___x_770_, v___x_778_, v___x_770_, v___x_778_, v___x_788_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
v___y_789_ = _res.v0;
v___y_790_ = _res.v1;
}
lean_dec_ref(v_xs_771_);
struct lean_results_1 _res = {v___y_789_, v___y_790_};
return _res;
}
else
{
lean_dec_ref(v_xs_771_);
struct lean_results_1 _res = {v___y_786_, v___y_787_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_packLambdas___lam__0___boxed(lean_object* v_es_791_, lean_object* v___x_792_, lean_object* v_xs_793_, lean_object* v_sort_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_){
_start:
{
uint8_t v___x_672__boxed_800_; lean_object* v_res_801_; 
v___x_672__boxed_800_ = lean_unbox(v___x_792_);
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_packLambdas___lam__0(v_es_791_, v___x_672__boxed_800_, v_xs_793_, v_sort_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
lean_dec(v___y_798_);
lean_dec_ref(v___y_797_);
lean_dec(v___y_796_);
lean_dec_ref(v___y_795_);
lean_dec_ref(v_sort_794_);
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_packLambdas(lean_object* v_type_802_, lean_object* v_es_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; uint8_t v___x_811_; 
v___x_809_ = lean_array_get_size(v_es_803_);
v___x_810_ = lean_unsigned_to_nat(1u);
v___x_811_ = lean_nat_dec_eq(v___x_809_, v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; lean_object* v___f_813_; 
v___x_812_ = lean_box(v___x_811_);
v___f_813_ = lean_alloc_closure((void*)(l_Lean_Meta_PProdN_packLambdas___lam__0___boxed), 9, 2);
lean_closure_set(v___f_813_, 0, v_es_803_);
lean_closure_set(v___f_813_, 1, v___x_812_);
return l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg(v_type_802_, v___f_813_, v___x_811_, v_a_804_, v_a_805_, v_a_806_, v_a_807_);
}
else
{
lean_object* v___x_816_; lean_object* v___x_817_; uint8_t v_tag_818_; 
lean_dec_ref(v_type_802_);
v___x_816_ = lean_unsigned_to_nat(0u);
v___x_817_ = lean_array_fget(v_es_803_, v___x_816_);
lean_dec_ref(v_es_803_);
v_tag_818_ = 0;
struct lean_results_1 _res = {v___x_817_, v_tag_818_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_packLambdas___boxed(lean_object* v_type_819_, lean_object* v_es_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_){
_start:
{
lean_object* v_res_826_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_packLambdas(v_type_819_, v_es_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
lean_dec(v_a_822_);
lean_dec_ref(v_a_821_);
return v_res_826_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_mkLambdas___lam__0(lean_object* v_es_827_, uint8_t v___x_828_, lean_object* v_xs_829_, lean_object* v_body_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
lean_object* v___y_836_; uint8_t v___y_837_; 
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_body_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
v___y_836_ = _res.v0;
v___y_837_ = _res.v1;
}
if (v___y_837_ == 0)
{
size_t v_sz_838_; size_t v___x_839_; lean_object* v___x_840_; lean_object* v___y_841_; uint8_t v___y_842_; 
v_sz_838_ = lean_array_size(v_es_827_);
v___x_839_ = ((size_t)0ULL);
lean_inc_ref(v_xs_829_);
v___x_840_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_PProdN_packLambdas_spec__1(v_xs_829_, v_sz_838_, v___x_839_, v_es_827_);
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_mk(v___y_836_, v___x_840_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
v___y_841_ = _res.v0;
v___y_842_ = _res.v1;
}
if (v___y_842_ == 0)
{
uint8_t v___x_843_; uint8_t v___x_844_; lean_object* v___y_845_; uint8_t v___y_846_; 
v___x_843_ = 1;
v___x_844_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_829_, v___y_841_, v___x_828_, v___x_843_, v___x_828_, v___x_843_, v___x_844_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
lean_dec_ref(v_xs_829_);
struct lean_results_1 _res = {v___y_845_, v___y_846_};
return _res;
}
else
{
lean_dec_ref(v_xs_829_);
struct lean_results_1 _res = {v___y_841_, v___y_842_};
return _res;
}
}
else
{
uint8_t v_tag_847_; 
lean_dec_ref(v_xs_829_);
lean_dec_ref(v_es_827_);
v_tag_847_ = 1;
struct lean_results_1 _res = {v___y_836_, v_tag_847_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_mkLambdas___lam__0___boxed(lean_object* v_es_848_, lean_object* v___x_849_, lean_object* v_xs_850_, lean_object* v_body_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
uint8_t v___x_281__boxed_857_; lean_object* v_res_858_; 
v___x_281__boxed_857_ = lean_unbox(v___x_849_);
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_mkLambdas___lam__0(v_es_848_, v___x_281__boxed_857_, v_xs_850_, v_body_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_);
v_res_858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_858_, 0, _res.v0);
}
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
return v_res_858_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_mkLambdas(lean_object* v_type_859_, lean_object* v_es_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; uint8_t v___x_868_; 
v___x_866_ = lean_array_get_size(v_es_860_);
v___x_867_ = lean_unsigned_to_nat(1u);
v___x_868_ = lean_nat_dec_eq(v___x_866_, v___x_867_);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; lean_object* v___f_870_; 
v___x_869_ = lean_box(v___x_868_);
v___f_870_ = lean_alloc_closure((void*)(l_Lean_Meta_PProdN_mkLambdas___lam__0___boxed), 9, 2);
lean_closure_set(v___f_870_, 0, v_es_860_);
lean_closure_set(v___f_870_, 1, v___x_869_);
return l_Lean_Meta_forallTelescope___at___00Lean_Meta_PProdN_packLambdas_spec__2___redArg(v_type_859_, v___f_870_, v___x_868_, v_a_861_, v_a_862_, v_a_863_, v_a_864_);
}
else
{
lean_object* v___x_873_; lean_object* v___x_874_; uint8_t v_tag_875_; 
lean_dec_ref(v_type_859_);
v___x_873_ = lean_unsigned_to_nat(0u);
v___x_874_ = lean_array_fget(v_es_860_, v___x_873_);
lean_dec_ref(v_es_860_);
v_tag_875_ = 0;
struct lean_results_1 _res = {v___x_874_, v_tag_875_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_mkLambdas___boxed(lean_object* v_type_876_, lean_object* v_es_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_){
_start:
{
lean_object* v_res_883_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_mkLambdas(v_type_876_, v_es_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_);
v_res_883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_883_, 0, _res.v0);
}
lean_dec(v_a_881_);
lean_dec_ref(v_a_880_);
lean_dec(v_a_879_);
lean_dec_ref(v_a_878_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_stripProjs(lean_object* v_e_884_){
_start:
{
if (lean_ptr_tag(v_e_884_) == 11)
{
lean_object* v_typeName_885_; 
v_typeName_885_ = lean_ctor_get(v_e_884_, 0);
if (lean_obj_tag(v_typeName_885_) == 1)
{
lean_object* v_pre_886_; 
v_pre_886_ = lean_ctor_get(v_typeName_885_, 0);
if (lean_obj_tag(v_pre_886_) == 0)
{
lean_object* v_struct_887_; lean_object* v_str_888_; lean_object* v___x_889_; uint8_t v___x_890_; 
v_struct_887_ = lean_ctor_get(v_e_884_, 2);
v_str_888_ = lean_ctor_get(v_typeName_885_, 1);
v___x_889_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__0));
v___x_890_ = lean_string_dec_eq(v_str_888_, v___x_889_);
if (v___x_890_ == 0)
{
lean_object* v___x_891_; uint8_t v___x_892_; 
v___x_891_ = ((lean_object*)(l_Lean_Meta_mkPProd___closed__2));
v___x_892_ = lean_string_dec_eq(v_str_888_, v___x_891_);
if (v___x_892_ == 0)
{
lean_inc_ref(v_e_884_);
return v_e_884_;
}
else
{
v_e_884_ = v_struct_887_;
goto _start;
}
}
else
{
v_e_884_ = v_struct_887_;
goto _start;
}
}
else
{
lean_inc_ref(v_e_884_);
return v_e_884_;
}
}
else
{
lean_inc_ref(v_e_884_);
return v_e_884_;
}
}
else
{
lean_inc_ref(v_e_884_);
return v_e_884_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_stripProjs___boxed(lean_object* v_e_895_){
_start:
{
lean_object* v_res_896_; 
v_res_896_ = l_Lean_Meta_PProdN_stripProjs(v_e_895_);
lean_dec_ref(v_e_895_);
return v_res_896_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg(lean_object* v_e_899_, lean_object* v_i_900_){
_start:
{
lean_object* v___x_914_; lean_object* v___x_915_; uint8_t v___x_916_; 
v___x_914_ = ((lean_object*)(l_Lean_Meta_mkPProdMk___closed__1));
v___x_915_ = lean_unsigned_to_nat(4u);
v___x_916_ = l_Lean_Expr_isAppOfArity(v_e_899_, v___x_914_, v___x_915_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; lean_object* v___x_918_; uint8_t v___x_919_; 
v___x_917_ = ((lean_object*)(l_Lean_Meta_mkPProdMk___closed__3));
v___x_918_ = lean_unsigned_to_nat(2u);
v___x_919_ = l_Lean_Expr_isAppOfArity(v_e_899_, v___x_917_, v___x_918_);
if (v___x_919_ == 0)
{
lean_object* v___x_920_; uint8_t v_tag_921_; 
v___x_920_ = ((lean_object*)(l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg___closed__0));
v_tag_921_ = 0;
struct lean_results_1 _res = {v___x_920_, v_tag_921_};
return _res;
}
else
{
goto v___jp_902_;
}
}
else
{
goto v___jp_902_;
}
v___jp_902_:
{
lean_object* v___x_903_; uint8_t v___x_904_; 
v___x_903_ = lean_unsigned_to_nat(0u);
v___x_904_ = lean_nat_dec_eq(v_i_900_, v___x_903_);
if (v___x_904_ == 0)
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; uint8_t v_tag_908_; 
v___x_905_ = l_Lean_Expr_appArg_x21(v_e_899_);
v___x_906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_906_, 0, v___x_905_);
v___x_907_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_907_, 0, v___x_906_);
v_tag_908_ = 0;
struct lean_results_1 _res = {v___x_907_, v_tag_908_};
return _res;
}
else
{
lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; uint8_t v_tag_913_; 
v___x_909_ = l_Lean_Expr_appFn_x21(v_e_899_);
v___x_910_ = l_Lean_Expr_appArg_x21(v___x_909_);
lean_dec_ref(v___x_909_);
v___x_911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_911_, 0, v___x_910_);
v___x_912_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_912_, 0, v___x_911_);
v_tag_913_ = 0;
struct lean_results_1 _res = {v___x_912_, v_tag_913_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg___boxed(lean_object* v_e_922_, lean_object* v_i_923_, lean_object* v_a_924_){
_start:
{
lean_object* v_res_925_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg(v_e_922_, v_i_923_);
v_res_925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_925_, 0, _res.v0);
}
lean_dec(v_i_923_);
lean_dec_ref(v_e_922_);
return v_res_925_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce(lean_object* v_e_926_, lean_object* v_i_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_){
_start:
{
return l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg(v_e_926_, v_i_927_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___boxed(lean_object* v_e_935_, lean_object* v_i_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_){
_start:
{
lean_object* v_res_942_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce(v_e_935_, v_i_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_);
v_res_942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_942_, 0, _res.v0);
}
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
lean_dec(v_a_938_);
lean_dec_ref(v_a_937_);
lean_dec(v_i_936_);
lean_dec_ref(v_e_935_);
return v_res_942_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_reduceProjs___lam__0(lean_object* v_x_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
lean_object* v___x_949_; uint8_t v_tag_950_; 
v___x_949_ = ((lean_object*)(l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg___closed__0));
v_tag_950_ = 0;
struct lean_results_1 _res = {v___x_949_, v_tag_950_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__0___boxed(lean_object* v_x_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v_res_957_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_reduceProjs___lam__0(v_x_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
v_res_957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_957_, 0, _res.v0);
}
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
lean_dec_ref(v_x_951_);
return v_res_957_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_reduceProjs___lam__1(lean_object* v_e_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_){
_start:
{
lean_object* v_e_x27_981_; lean_object* v_e_x27_986_; lean_object* v___y_998_; uint8_t v___y_999_; 
lean_inc_ref(v_e_974_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_974_, v___y_976_);
v___y_998_ = _res.v0;
v___y_999_ = _res.v1;
}
if (v___y_999_ == 0)
{
lean_object* v___x_1000_; uint8_t v___x_1001_; 
v___x_1000_ = l_Lean_Expr_cleanupAnnotations(v___y_998_);
lean_dec(v___y_998_);
v___x_1001_ = l_Lean_Expr_isApp(v___x_1000_);
if (v___x_1001_ == 0)
{
lean_dec_ref(v___x_1000_);
goto v___jp_990_;
}
else
{
lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_1002_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1000_);
v___x_1003_ = l_Lean_Expr_isApp(v___x_1002_);
if (v___x_1003_ == 0)
{
lean_dec_ref(v___x_1002_);
lean_dec_ref(v___x_1000_);
goto v___jp_990_;
}
else
{
lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1004_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1002_);
lean_dec_ref(v___x_1002_);
v___x_1005_ = l_Lean_Expr_isApp(v___x_1004_);
if (v___x_1005_ == 0)
{
lean_dec_ref(v___x_1004_);
lean_dec_ref(v___x_1000_);
goto v___jp_990_;
}
else
{
lean_object* v_arg_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; uint8_t v___x_1009_; 
v_arg_1006_ = lean_ctor_get(v___x_1000_, 1);
lean_inc_ref(v_arg_1006_);
lean_dec_ref(v___x_1000_);
v___x_1007_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1004_);
lean_dec_ref(v___x_1004_);
v___x_1008_ = ((lean_object*)(l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__1));
v___x_1009_ = l_Lean_Expr_isConstOf(v___x_1007_, v___x_1008_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; uint8_t v___x_1011_; 
v___x_1010_ = ((lean_object*)(l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__3));
v___x_1011_ = l_Lean_Expr_isConstOf(v___x_1007_, v___x_1010_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1012_; uint8_t v___x_1013_; 
v___x_1012_ = ((lean_object*)(l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__5));
v___x_1013_ = l_Lean_Expr_isConstOf(v___x_1007_, v___x_1012_);
if (v___x_1013_ == 0)
{
lean_object* v___x_1014_; uint8_t v___x_1015_; 
v___x_1014_ = ((lean_object*)(l_Lean_Meta_PProdN_reduceProjs___lam__1___closed__7));
v___x_1015_ = l_Lean_Expr_isConstOf(v___x_1007_, v___x_1014_);
lean_dec_ref(v___x_1007_);
if (v___x_1015_ == 0)
{
lean_dec_ref(v_arg_1006_);
goto v___jp_990_;
}
else
{
lean_dec_ref(v_e_974_);
v_e_x27_986_ = v_arg_1006_;
goto v___jp_985_;
}
}
else
{
lean_dec_ref(v___x_1007_);
lean_dec_ref(v_e_974_);
v_e_x27_986_ = v_arg_1006_;
goto v___jp_985_;
}
}
else
{
lean_dec_ref(v___x_1007_);
lean_dec_ref(v_e_974_);
v_e_x27_981_ = v_arg_1006_;
goto v___jp_980_;
}
}
else
{
lean_dec_ref(v___x_1007_);
lean_dec_ref(v_e_974_);
v_e_x27_981_ = v_arg_1006_;
goto v___jp_980_;
}
}
}
}
}
else
{
uint8_t v_tag_1016_; 
lean_dec_ref(v_e_974_);
v_tag_1016_ = 1;
struct lean_results_1 _res = {v___y_998_, v_tag_1016_};
return _res;
}
v___jp_980_:
{
lean_object* v___x_982_; lean_object* v___y_983_; uint8_t v___y_984_; 
v___x_982_ = lean_unsigned_to_nat(1u);
{
struct lean_results_1 _res = l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg(v_e_x27_981_, v___x_982_);
v___y_983_ = _res.v0;
v___y_984_ = _res.v1;
}
lean_dec_ref(v_e_x27_981_);
struct lean_results_1 _res = {v___y_983_, v___y_984_};
return _res;
}
v___jp_985_:
{
lean_object* v___x_987_; lean_object* v___y_988_; uint8_t v___y_989_; 
v___x_987_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg(v_e_x27_986_, v___x_987_);
v___y_988_ = _res.v0;
v___y_989_ = _res.v1;
}
lean_dec_ref(v_e_x27_986_);
struct lean_results_1 _res = {v___y_988_, v___y_989_};
return _res;
}
v___jp_990_:
{
uint8_t v___x_991_; 
v___x_991_ = l_Lean_Expr_isProj(v_e_974_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; uint8_t v_tag_993_; 
lean_dec_ref(v_e_974_);
v___x_992_ = ((lean_object*)(l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg___closed__0));
v_tag_993_ = 0;
struct lean_results_1 _res = {v___x_992_, v_tag_993_};
return _res;
}
else
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___y_996_; uint8_t v___y_997_; 
v___x_994_ = l_Lean_Expr_projExpr_x21(v_e_974_);
v___x_995_ = l_Lean_Expr_projIdx_x21(v_e_974_);
lean_dec_ref(v_e_974_);
{
struct lean_results_1 _res = l___private_Lean_Meta_PProdN_0__Lean_Meta_PProdN_reduceProjs_reduce___redArg(v___x_994_, v___x_995_);
v___y_996_ = _res.v0;
v___y_997_ = _res.v1;
}
lean_dec(v___x_995_);
lean_dec_ref(v___x_994_);
struct lean_results_1 _res = {v___y_996_, v___y_997_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_reduceProjs___lam__1___boxed(lean_object* v_e_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v_res_1023_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_reduceProjs___lam__1(v_e_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
v_res_1023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1023_, 0, _res.v0);
}
lean_dec(v___y_1021_);
lean_dec_ref(v___y_1020_);
lean_dec(v___y_1019_);
lean_dec_ref(v___y_1018_);
return v_res_1023_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1024_ = lean_box(0);
v___x_1025_ = l_Lean_interruptExceptionId;
v___x_1026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
lean_ctor_set(v___x_1026_, 1, v___x_1024_);
return v___x_1026_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_1028_; uint8_t v_tag_1029_; 
v___x_1028_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v_tag_1029_ = 1;
struct lean_results_1 _res = {v___x_1028_, v_tag_1029_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_1030_){
_start:
{
lean_object* v_res_1031_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg();
v_res_1031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1031_, 0, _res.v0);
}
return v_res_1031_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1037_ = l_Lean_maxRecDepthErrorMessage;
v___x_1038_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1037_);
return v___x_1038_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; 
v___x_1039_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__3);
v___x_1040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1040_, 0, v___x_1039_);
return v___x_1040_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1041_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_1042_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_1043_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1042_);
lean_ctor_set(v___x_1043_, 1, v___x_1041_);
return v___x_1043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_1044_){
_start:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; uint8_t v_tag_1048_; 
v___x_1046_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_1047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1047_, 0, v_ref_1044_);
lean_ctor_set(v___x_1047_, 1, v___x_1046_);
v_tag_1048_ = 1;
struct lean_results_1 _res = {v___x_1047_, v_tag_1048_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_1049_, lean_object* v___y_1050_){
_start:
{
lean_object* v_res_1051_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1049_);
v_res_1051_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1051_, 0, _res.v0);
}
return v_res_1051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4___redArg(lean_object* v_x_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v___y_1060_; uint8_t v___y_1064_; lean_object* v___y_1065_; uint8_t v___y_1066_; uint8_t v___y_1067_; uint16_t v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v_toCold_1075_; lean_object* v_currRecDepth_1076_; lean_object* v_ref_1077_; uint16_t v_optionFlags_1078_; uint8_t v_suppressElabErrors_1079_; uint8_t v_checkDeprecated_1080_; uint8_t v_isRecordingDeps_1081_; lean_object* v_maxRecDepth_1082_; lean_object* v_cancelTk_x3f_1083_; 
v_toCold_1075_ = lean_ctor_get(v___y_1056_, 0);
v_currRecDepth_1076_ = lean_ctor_get(v___y_1056_, 1);
v_ref_1077_ = lean_ctor_get(v___y_1056_, 2);
v_optionFlags_1078_ = lean_ctor_get_uint16(v___y_1056_, sizeof(void*)*3);
v_suppressElabErrors_1079_ = lean_ctor_get_uint8(v___y_1056_, sizeof(void*)*3 + 2);
v_checkDeprecated_1080_ = lean_ctor_get_uint8(v___y_1056_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1081_ = lean_ctor_get_uint8(v___y_1056_, sizeof(void*)*3 + 4);
v_maxRecDepth_1082_ = lean_ctor_get(v_toCold_1075_, 3);
v_cancelTk_x3f_1083_ = lean_ctor_get(v_toCold_1075_, 10);
if (lean_obj_tag(v_cancelTk_x3f_1083_) == 1)
{
lean_object* v_val_1089_; uint8_t v___x_1090_; 
v_val_1089_ = lean_ctor_get(v_cancelTk_x3f_1083_, 0);
v___x_1090_ = l_IO_CancelToken_isSet(v_val_1089_);
if (v___x_1090_ == 0)
{
goto v___jp_1084_;
}
else
{
lean_object* v___y_1091_; uint8_t v___y_1092_; uint8_t v_tag_1093_; 
lean_dec_ref(v_x_1052_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg();
v___y_1091_ = _res.v0;
v___y_1092_ = _res.v1;
}
v_tag_1093_ = 1;
struct lean_results_1 _res = {v___y_1091_, v_tag_1093_};
return _res;
}
}
else
{
goto v___jp_1084_;
}
v___jp_1059_:
{
if (lean_ptr_tag(v___y_1060_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1060_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1060_);
lean_dec_ref(v___y_1060_);
return _res;
}
else
{
lean_object* v_a_1061_; uint8_t v_tag_1062_; 
v_a_1061_ = lean_ctor_get(v___y_1060_, 0);
lean_inc(v_a_1061_);
lean_dec_ref_known(v___y_1060_, 1);
v_tag_1062_ = 1;
struct lean_results_1 _res = {v_a_1061_, v_tag_1062_};
return _res;
}
}
v___jp_1063_:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1071_ = lean_unsigned_to_nat(1u);
v___x_1072_ = lean_nat_add(v___y_1070_, v___x_1071_);
lean_inc_ref(v___y_1065_);
v___x_1073_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1073_, 0, v___y_1065_);
lean_ctor_set(v___x_1073_, 1, v___x_1072_);
lean_ctor_set(v___x_1073_, 2, v___y_1069_);
lean_ctor_set_uint16(v___x_1073_, sizeof(void*)*3, v___y_1068_);
lean_ctor_set_uint8(v___x_1073_, sizeof(void*)*3 + 2, v___y_1066_);
lean_ctor_set_uint8(v___x_1073_, sizeof(void*)*3 + 3, v___y_1067_);
lean_ctor_set_uint8(v___x_1073_, sizeof(void*)*3 + 4, v___y_1064_);
lean_inc(v___y_1057_);
lean_inc(v___y_1055_);
lean_inc_ref(v___y_1054_);
lean_inc(v___y_1053_);
v___x_1074_ = lean_apply_6(v_x_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___x_1073_, v___y_1057_, lean_box(0));
v___y_1060_ = v___x_1074_;
goto v___jp_1059_;
}
v___jp_1084_:
{
lean_object* v___x_1085_; uint8_t v___x_1086_; 
v___x_1085_ = lean_unsigned_to_nat(0u);
v___x_1086_ = lean_nat_dec_eq(v_maxRecDepth_1082_, v___x_1085_);
if (v___x_1086_ == 0)
{
uint8_t v___x_1087_; 
v___x_1087_ = lean_nat_dec_eq(v_currRecDepth_1076_, v_maxRecDepth_1082_);
if (v___x_1087_ == 0)
{
lean_inc(v_ref_1077_);
v___y_1064_ = v_isRecordingDeps_1081_;
v___y_1065_ = v_toCold_1075_;
v___y_1066_ = v_suppressElabErrors_1079_;
v___y_1067_ = v_checkDeprecated_1080_;
v___y_1068_ = v_optionFlags_1078_;
v___y_1069_ = v_ref_1077_;
v___y_1070_ = v_currRecDepth_1076_;
goto v___jp_1063_;
}
else
{
lean_object* v___x_1088_; 
lean_dec_ref(v_x_1052_);
lean_inc(v_ref_1077_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1077_);
v___x_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1088_, 0, _res.v0);
}
v___y_1060_ = v___x_1088_;
goto v___jp_1059_;
}
}
else
{
lean_inc(v_ref_1077_);
v___y_1064_ = v_isRecordingDeps_1081_;
v___y_1065_ = v_toCold_1075_;
v___y_1066_ = v_suppressElabErrors_1079_;
v___y_1067_ = v_checkDeprecated_1080_;
v___y_1068_ = v_optionFlags_1078_;
v___y_1069_ = v_ref_1077_;
v___y_1070_ = v_currRecDepth_1076_;
goto v___jp_1063_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
lean_object* v_res_1101_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4___redArg(v_x_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
v_res_1101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1101_, 0, _res.v0);
}
lean_dec(v___y_1099_);
lean_dec_ref(v___y_1098_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
return v_res_1101_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_1102_, lean_object* v_x_1103_){
_start:
{
if (!lean_is_scalar(v_x_1103_))
{
lean_object* v_key_1105_; lean_object* v_tail_1106_; uint8_t v___x_1107_; 
v_key_1105_ = lean_ctor_get(v_x_1103_, 0);
v_tail_1106_ = lean_ctor_get(v_x_1103_, 2);
v___x_1107_ = l_Lean_ExprStructEq_beq(v_key_1105_, v_a_1102_);
if (v___x_1107_ == 0)
{
v_x_1103_ = v_tail_1106_;
goto _start;
}
else
{
return v___x_1107_;
}
}
else
{
uint8_t v___x_1104_; 
v___x_1104_ = 0;
return v___x_1104_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object* v_a_1109_, lean_object* v_x_1110_){
_start:
{
uint8_t v_res_1111_; lean_object* v_r_1112_; 
v_res_1111_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1109_, v_x_1110_);
lean_dec(v_x_1110_);
lean_dec_ref(v_a_1109_);
v_r_1112_ = lean_box(v_res_1111_);
return v_r_1112_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_x_1113_, lean_object* v_x_1114_){
_start:
{
if (!lean_is_scalar(v_x_1114_))
{
lean_object* v_key_1115_; lean_object* v_value_1116_; lean_object* v_tail_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1140_; 
v_key_1115_ = lean_ctor_get(v_x_1114_, 0);
v_value_1116_ = lean_ctor_get(v_x_1114_, 1);
v_tail_1117_ = lean_ctor_get(v_x_1114_, 2);
v_isSharedCheck_1140_ = !lean_is_exclusive(v_x_1114_);
if (v_isSharedCheck_1140_ == 0)
{
v___x_1119_ = v_x_1114_;
v_isShared_1120_ = v_isSharedCheck_1140_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_tail_1117_);
lean_inc(v_value_1116_);
lean_inc(v_key_1115_);
lean_dec(v_x_1114_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1140_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___x_1121_; uint64_t v___x_1122_; uint64_t v___x_1123_; uint64_t v___x_1124_; uint64_t v_fold_1125_; uint64_t v___x_1126_; uint64_t v___x_1127_; uint64_t v___x_1128_; size_t v___x_1129_; size_t v___x_1130_; size_t v___x_1131_; size_t v___x_1132_; size_t v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1136_; 
v___x_1121_ = lean_array_get_size(v_x_1113_);
v___x_1122_ = l_Lean_ExprStructEq_hash(v_key_1115_);
v___x_1123_ = 32ULL;
v___x_1124_ = lean_uint64_shift_right(v___x_1122_, v___x_1123_);
v_fold_1125_ = lean_uint64_xor(v___x_1122_, v___x_1124_);
v___x_1126_ = 16ULL;
v___x_1127_ = lean_uint64_shift_right(v_fold_1125_, v___x_1126_);
v___x_1128_ = lean_uint64_xor(v_fold_1125_, v___x_1127_);
v___x_1129_ = lean_uint64_to_usize(v___x_1128_);
v___x_1130_ = lean_usize_of_nat(v___x_1121_);
v___x_1131_ = ((size_t)1ULL);
v___x_1132_ = lean_usize_sub(v___x_1130_, v___x_1131_);
v___x_1133_ = lean_usize_land(v___x_1129_, v___x_1132_);
v___x_1134_ = lean_array_uget_borrowed(v_x_1113_, v___x_1133_);
lean_inc(v___x_1134_);
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 2, v___x_1134_);
v___x_1136_ = v___x_1119_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v_key_1115_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v_value_1116_);
lean_ctor_set(v_reuseFailAlloc_1139_, 2, v___x_1134_);
v___x_1136_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
lean_object* v___x_1137_; 
v___x_1137_ = lean_array_uset(v_x_1113_, v___x_1133_, v___x_1136_);
v_x_1113_ = v___x_1137_;
v_x_1114_ = v_tail_1117_;
goto _start;
}
}
}
else
{
return v_x_1113_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object* v_i_1141_, lean_object* v_source_1142_, lean_object* v_target_1143_){
_start:
{
lean_object* v___x_1144_; uint8_t v___x_1145_; 
v___x_1144_ = lean_array_get_size(v_source_1142_);
v___x_1145_ = lean_nat_dec_lt(v_i_1141_, v___x_1144_);
if (v___x_1145_ == 0)
{
lean_dec_ref(v_source_1142_);
lean_dec(v_i_1141_);
return v_target_1143_;
}
else
{
lean_object* v_xs_1146_; lean_object* v_es_1147_; lean_object* v___x_1148_; lean_object* v_source_1149_; lean_object* v_target_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; 
v_xs_1146_ = lean_ensure_exclusive_array(v_source_1142_);
v_es_1147_ = lean_array_fget_borrowed(v_xs_1146_, v_i_1141_);
v___x_1148_ = lean_box(0);
v_source_1149_ = lean_array_fset_exclusive_no_dec(v_xs_1146_, v_i_1141_, v___x_1148_);
v_target_1150_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_1143_, v_es_1147_);
v___x_1151_ = lean_unsigned_to_nat(1u);
v___x_1152_ = lean_nat_add(v_i_1141_, v___x_1151_);
lean_dec(v_i_1141_);
v_i_1141_ = v___x_1152_;
v_source_1142_ = v_source_1149_;
v_target_1143_ = v_target_1150_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_1154_){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v_nbuckets_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1155_ = lean_array_get_size(v_data_1154_);
v___x_1156_ = lean_unsigned_to_nat(2u);
v_nbuckets_1157_ = lean_nat_mul(v___x_1155_, v___x_1156_);
v___x_1158_ = lean_unsigned_to_nat(0u);
v___x_1159_ = lean_box(0);
v___x_1160_ = lean_mk_array(v_nbuckets_1157_, v___x_1159_);
v___x_1161_ = lean_array_propagate_mark(v_data_1154_, v___x_1160_);
v___x_1162_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_1158_, v_data_1154_, v___x_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_1163_, lean_object* v_b_1164_, lean_object* v_x_1165_){
_start:
{
if (!lean_is_scalar(v_x_1165_))
{
lean_object* v_key_1166_; lean_object* v_value_1167_; lean_object* v_tail_1168_; lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1180_; 
v_key_1166_ = lean_ctor_get(v_x_1165_, 0);
v_value_1167_ = lean_ctor_get(v_x_1165_, 1);
v_tail_1168_ = lean_ctor_get(v_x_1165_, 2);
v_isSharedCheck_1180_ = !lean_is_exclusive(v_x_1165_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1170_ = v_x_1165_;
v_isShared_1171_ = v_isSharedCheck_1180_;
goto v_resetjp_1169_;
}
else
{
lean_inc(v_tail_1168_);
lean_inc(v_value_1167_);
lean_inc(v_key_1166_);
lean_dec(v_x_1165_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1180_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
uint8_t v___x_1172_; 
v___x_1172_ = l_Lean_ExprStructEq_beq(v_key_1166_, v_a_1163_);
if (v___x_1172_ == 0)
{
lean_object* v___x_1173_; lean_object* v___x_1175_; 
v___x_1173_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1163_, v_b_1164_, v_tail_1168_);
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 2, v___x_1173_);
v___x_1175_ = v___x_1170_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v_key_1166_);
lean_ctor_set(v_reuseFailAlloc_1176_, 1, v_value_1167_);
lean_ctor_set(v_reuseFailAlloc_1176_, 2, v___x_1173_);
v___x_1175_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
return v___x_1175_;
}
}
else
{
lean_object* v___x_1178_; 
lean_dec(v_value_1167_);
lean_dec(v_key_1166_);
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 1, v_b_1164_);
lean_ctor_set(v___x_1170_, 0, v_a_1163_);
v___x_1178_ = v___x_1170_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v_a_1163_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v_b_1164_);
lean_ctor_set(v_reuseFailAlloc_1179_, 2, v_tail_1168_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
return v___x_1178_;
}
}
}
}
else
{
lean_dec(v_b_1164_);
lean_dec_ref(v_a_1163_);
return v_x_1165_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5___redArg(lean_object* v_m_1181_, lean_object* v_a_1182_, lean_object* v_b_1183_){
_start:
{
lean_object* v_size_1184_; lean_object* v_buckets_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1228_; 
v_size_1184_ = lean_ctor_get(v_m_1181_, 0);
v_buckets_1185_ = lean_ctor_get(v_m_1181_, 1);
v_isSharedCheck_1228_ = !lean_is_exclusive(v_m_1181_);
if (v_isSharedCheck_1228_ == 0)
{
v___x_1187_ = v_m_1181_;
v_isShared_1188_ = v_isSharedCheck_1228_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_buckets_1185_);
lean_inc(v_size_1184_);
lean_dec(v_m_1181_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1228_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1189_; uint64_t v___x_1190_; uint64_t v___x_1191_; uint64_t v___x_1192_; uint64_t v_fold_1193_; uint64_t v___x_1194_; uint64_t v___x_1195_; uint64_t v___x_1196_; size_t v___x_1197_; size_t v___x_1198_; size_t v___x_1199_; size_t v___x_1200_; size_t v___x_1201_; lean_object* v_bkt_1202_; uint8_t v___x_1203_; 
v___x_1189_ = lean_array_get_size(v_buckets_1185_);
v___x_1190_ = l_Lean_ExprStructEq_hash(v_a_1182_);
v___x_1191_ = 32ULL;
v___x_1192_ = lean_uint64_shift_right(v___x_1190_, v___x_1191_);
v_fold_1193_ = lean_uint64_xor(v___x_1190_, v___x_1192_);
v___x_1194_ = 16ULL;
v___x_1195_ = lean_uint64_shift_right(v_fold_1193_, v___x_1194_);
v___x_1196_ = lean_uint64_xor(v_fold_1193_, v___x_1195_);
v___x_1197_ = lean_uint64_to_usize(v___x_1196_);
v___x_1198_ = lean_usize_of_nat(v___x_1189_);
v___x_1199_ = ((size_t)1ULL);
v___x_1200_ = lean_usize_sub(v___x_1198_, v___x_1199_);
v___x_1201_ = lean_usize_land(v___x_1197_, v___x_1200_);
v_bkt_1202_ = lean_array_uget_borrowed(v_buckets_1185_, v___x_1201_);
v___x_1203_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1182_, v_bkt_1202_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; lean_object* v_size_x27_1205_; lean_object* v___x_1206_; lean_object* v_buckets_x27_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; uint8_t v___x_1213_; 
v___x_1204_ = lean_unsigned_to_nat(1u);
v_size_x27_1205_ = lean_nat_add(v_size_1184_, v___x_1204_);
lean_dec(v_size_1184_);
lean_inc(v_bkt_1202_);
v___x_1206_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1206_, 0, v_a_1182_);
lean_ctor_set(v___x_1206_, 1, v_b_1183_);
lean_ctor_set(v___x_1206_, 2, v_bkt_1202_);
v_buckets_x27_1207_ = lean_array_uset(v_buckets_1185_, v___x_1201_, v___x_1206_);
v___x_1208_ = lean_unsigned_to_nat(4u);
v___x_1209_ = lean_nat_mul(v_size_x27_1205_, v___x_1208_);
v___x_1210_ = lean_unsigned_to_nat(3u);
v___x_1211_ = lean_nat_div(v___x_1209_, v___x_1210_);
lean_dec(v___x_1209_);
v___x_1212_ = lean_array_get_size(v_buckets_x27_1207_);
v___x_1213_ = lean_nat_dec_le(v___x_1211_, v___x_1212_);
lean_dec(v___x_1211_);
if (v___x_1213_ == 0)
{
lean_object* v_val_1214_; lean_object* v___x_1216_; 
v_val_1214_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_1207_);
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 1, v_val_1214_);
lean_ctor_set(v___x_1187_, 0, v_size_x27_1205_);
v___x_1216_ = v___x_1187_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v_size_x27_1205_);
lean_ctor_set(v_reuseFailAlloc_1217_, 1, v_val_1214_);
v___x_1216_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
return v___x_1216_;
}
}
else
{
lean_object* v___x_1219_; 
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 1, v_buckets_x27_1207_);
lean_ctor_set(v___x_1187_, 0, v_size_x27_1205_);
v___x_1219_ = v___x_1187_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v_size_x27_1205_);
lean_ctor_set(v_reuseFailAlloc_1220_, 1, v_buckets_x27_1207_);
v___x_1219_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
return v___x_1219_;
}
}
}
else
{
lean_object* v___x_1221_; lean_object* v_buckets_x27_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1226_; 
lean_inc(v_bkt_1202_);
v___x_1221_ = lean_box(0);
v_buckets_x27_1222_ = lean_array_uset(v_buckets_1185_, v___x_1201_, v___x_1221_);
v___x_1223_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1182_, v_b_1183_, v_bkt_1202_);
v___x_1224_ = lean_array_uset(v_buckets_x27_1222_, v___x_1201_, v___x_1223_);
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 1, v___x_1224_);
v___x_1226_ = v___x_1187_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_size_1184_);
lean_ctor_set(v_reuseFailAlloc_1227_, 1, v___x_1224_);
v___x_1226_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
return v___x_1226_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__2(lean_object* v_a_1229_, lean_object* v_e_1230_, lean_object* v_a_1231_){
_start:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1233_ = lean_st_ref_take(v_a_1229_);
v___x_1234_ = lean_box(0);
v___x_1235_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5___redArg(v___x_1233_, v_e_1230_, v_a_1231_);
v___x_1236_ = lean_st_ref_put(v_a_1229_, v___x_1235_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__2___boxed(lean_object* v_a_1237_, lean_object* v_e_1238_, lean_object* v_a_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__2(v_a_1237_, v_e_1238_, v_a_1239_);
lean_dec(v_a_1237_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_1242_, lean_object* v_x_1243_){
_start:
{
if (!lean_is_scalar(v_x_1243_))
{
lean_object* v_key_1245_; lean_object* v_value_1246_; lean_object* v_tail_1247_; uint8_t v___x_1248_; 
v_key_1245_ = lean_ctor_get(v_x_1243_, 0);
v_value_1246_ = lean_ctor_get(v_x_1243_, 1);
v_tail_1247_ = lean_ctor_get(v_x_1243_, 2);
v___x_1248_ = l_Lean_ExprStructEq_beq(v_key_1245_, v_a_1242_);
if (v___x_1248_ == 0)
{
v_x_1243_ = v_tail_1247_;
goto _start;
}
else
{
lean_object* v___x_1250_; 
lean_inc(v_value_1246_);
v___x_1250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1250_, 0, v_value_1246_);
return v___x_1250_;
}
}
else
{
lean_object* v___x_1244_; 
v___x_1244_ = lean_box(0);
return v___x_1244_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_1251_, lean_object* v_x_1252_){
_start:
{
lean_object* v_res_1253_; 
v_res_1253_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1251_, v_x_1252_);
lean_dec(v_x_1252_);
lean_dec_ref(v_a_1251_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1___redArg(lean_object* v_m_1254_, lean_object* v_a_1255_){
_start:
{
lean_object* v_buckets_1256_; lean_object* v___x_1257_; uint64_t v___x_1258_; uint64_t v___x_1259_; uint64_t v___x_1260_; uint64_t v_fold_1261_; uint64_t v___x_1262_; uint64_t v___x_1263_; uint64_t v___x_1264_; size_t v___x_1265_; size_t v___x_1266_; size_t v___x_1267_; size_t v___x_1268_; size_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v_buckets_1256_ = lean_ctor_get(v_m_1254_, 1);
v___x_1257_ = lean_array_get_size(v_buckets_1256_);
v___x_1258_ = l_Lean_ExprStructEq_hash(v_a_1255_);
v___x_1259_ = 32ULL;
v___x_1260_ = lean_uint64_shift_right(v___x_1258_, v___x_1259_);
v_fold_1261_ = lean_uint64_xor(v___x_1258_, v___x_1260_);
v___x_1262_ = 16ULL;
v___x_1263_ = lean_uint64_shift_right(v_fold_1261_, v___x_1262_);
v___x_1264_ = lean_uint64_xor(v_fold_1261_, v___x_1263_);
v___x_1265_ = lean_uint64_to_usize(v___x_1264_);
v___x_1266_ = lean_usize_of_nat(v___x_1257_);
v___x_1267_ = ((size_t)1ULL);
v___x_1268_ = lean_usize_sub(v___x_1266_, v___x_1267_);
v___x_1269_ = lean_usize_land(v___x_1265_, v___x_1268_);
v___x_1270_ = lean_array_uget_borrowed(v_buckets_1256_, v___x_1269_);
v___x_1271_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1255_, v___x_1270_);
return v___x_1271_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_1272_, lean_object* v_a_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1___redArg(v_m_1272_, v_a_1273_);
lean_dec_ref(v_a_1273_);
lean_dec_ref(v_m_1272_);
return v_res_1274_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_1275_, lean_object* v_x_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_){
_start:
{
lean_object* v___x_1282_; uint8_t v_tag_1283_; 
v___x_1282_ = lean_apply_1(v_x_1276_, lean_box(0));
v_tag_1283_ = 0;
struct lean_results_1 _res = {v___x_1282_, v_tag_1283_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1284_, lean_object* v_x_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
lean_object* v_res_1291_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__0(v_00_u03b1_1284_, v_x_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_);
v_res_1291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1291_, 0, _res.v0);
}
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
return v_res_1291_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__3(lean_object* v_pre_1293_, lean_object* v_post_1294_, size_t v_sz_1295_, size_t v_i_1296_, lean_object* v_bs_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
uint8_t v___x_1304_; 
v___x_1304_ = lean_usize_dec_lt(v_i_1296_, v_sz_1295_);
if (v___x_1304_ == 0)
{
uint8_t v_tag_1305_; 
lean_dec_ref(v_post_1294_);
lean_dec_ref(v_pre_1293_);
v_tag_1305_ = 0;
struct lean_results_1 _res = {v_bs_1297_, v_tag_1305_};
return _res;
}
else
{
lean_object* v_v_1306_; lean_object* v___x_1307_; lean_object* v_bs_x27_1308_; lean_object* v___y_1309_; uint8_t v___y_1310_; 
v_v_1306_ = lean_array_uget(v_bs_1297_, v_i_1296_);
v___x_1307_ = lean_unsigned_to_nat(0u);
v_bs_x27_1308_ = lean_array_uset(v_bs_1297_, v_i_1296_, v___x_1307_);
lean_inc_ref(v_post_1294_);
lean_inc_ref(v_pre_1293_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1293_, v_post_1294_, v_v_1306_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_);
v___y_1309_ = _res.v0;
v___y_1310_ = _res.v1;
}
if (v___y_1310_ == 0)
{
size_t v___x_1311_; size_t v___x_1312_; lean_object* v___x_1313_; 
v___x_1311_ = ((size_t)1ULL);
v___x_1312_ = lean_usize_add(v_i_1296_, v___x_1311_);
v___x_1313_ = lean_array_uset(v_bs_x27_1308_, v_i_1296_, v___y_1309_);
v_i_1296_ = v___x_1312_;
v_bs_1297_ = v___x_1313_;
goto _start;
}
else
{
uint8_t v_tag_1316_; 
lean_dec_ref(v_bs_x27_1308_);
lean_dec_ref(v_post_1294_);
lean_dec_ref(v_pre_1293_);
v_tag_1316_ = 1;
struct lean_results_1 _res = {v___y_1309_, v_tag_1316_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__1(lean_object* v___x_1317_, lean_object* v_pre_1318_, lean_object* v_e_1319_, lean_object* v_post_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_){
_start:
{
lean_object* v___y_1327_; uint8_t v___y_1328_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1317_, v___y_1324_, v___y_1325_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
if (v___y_1328_ == 0)
{
lean_object* v___x_1329_; 
lean_dec(v___y_1327_);
lean_inc_ref(v_pre_1318_);
lean_inc(v___y_1325_);
lean_inc_ref(v___y_1324_);
lean_inc(v___y_1323_);
lean_inc_ref(v___y_1322_);
lean_inc_ref(v_e_1319_);
v___x_1329_ = lean_apply_6(v_pre_1318_, v_e_1319_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_, lean_box(0));
if (lean_ptr_tag(v___x_1329_) == 0)
{
lean_object* v_a_1330_; lean_object* v___y_1332_; lean_object* v_f_1333_; lean_object* v_args_1334_; lean_object* v___y_1346_; 
v_a_1330_ = lean_ctor_get(v___x_1329_, 0);
lean_inc(v_a_1330_);
lean_dec_ref_known(v___x_1329_, 1);
switch(lean_obj_tag(v_a_1330_))
{
case 0:
{
lean_object* v_e_1462_; uint8_t v_tag_1463_; 
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_e_1319_);
lean_dec_ref(v_pre_1318_);
v_e_1462_ = lean_ctor_get(v_a_1330_, 0);
lean_inc_ref(v_e_1462_);
lean_dec_ref_known(v_a_1330_, 1);
v_tag_1463_ = 0;
struct lean_results_1 _res = {v_e_1462_, v_tag_1463_};
return _res;
}
case 1:
{
lean_object* v_e_1464_; lean_object* v___y_1465_; uint8_t v___y_1466_; 
lean_dec_ref(v_e_1319_);
v_e_1464_ = lean_ctor_get(v_a_1330_, 0);
lean_inc_ref(v_e_1464_);
lean_dec_ref_known(v_a_1330_, 1);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_e_1464_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1465_ = _res.v0;
v___y_1466_ = _res.v1;
}
if (v___y_1466_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___y_1465_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1465_, v___y_1466_};
return _res;
}
}
case 2:
{
lean_object* v_e_x3f_1469_; 
v_e_x3f_1469_ = lean_ctor_get(v_a_1330_, 0);
lean_inc(v_e_x3f_1469_);
lean_dec_ref_known(v_a_1330_, 1);
if (!lean_is_scalar(v_e_x3f_1469_))
{
lean_object* v_val_1470_; 
lean_dec_ref(v_e_1319_);
v_val_1470_ = lean_ctor_get(v_e_x3f_1469_, 0);
lean_inc(v_val_1470_);
lean_dec_ref_known(v_e_x3f_1469_, 1);
v___y_1346_ = v_val_1470_;
goto v___jp_1345_;
}
else
{
v___y_1346_ = v_e_1319_;
goto v___jp_1345_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1331_:
{
lean_object* v___y_1335_; uint8_t v___y_1336_; 
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_f_1333_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1335_ = _res.v0;
v___y_1336_ = _res.v1;
}
if (v___y_1336_ == 0)
{
size_t v_sz_1337_; size_t v___x_1338_; lean_object* v___y_1339_; uint8_t v___y_1340_; 
v_sz_1337_ = lean_array_size(v_args_1334_);
v___x_1338_ = ((size_t)0ULL);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__3(v_pre_1318_, v_post_1320_, v_sz_1337_, v___x_1338_, v_args_1334_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1339_ = _res.v0;
v___y_1340_ = _res.v1;
}
if (v___y_1340_ == 0)
{
lean_object* v___x_1341_; 
v___x_1341_ = l_Lean_Expr_updateAppN(v___y_1332_, v___y_1335_, v___y_1339_);
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1332_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1341_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
uint8_t v_tag_1344_; 
lean_dec(v___y_1335_);
lean_dec_ref(v___y_1332_);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
v_tag_1344_ = 1;
struct lean_results_1 _res = {v___y_1339_, v_tag_1344_};
return _res;
}
}
else
{
lean_dec_ref(v_args_1334_);
lean_dec_ref(v___y_1332_);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1335_, v___y_1336_};
return _res;
}
}
v___jp_1345_:
{
switch(lean_ptr_tag(v___y_1346_))
{
case 7:
{
lean_object* v_binderName_1347_; lean_object* v_binderType_1348_; lean_object* v_body_1349_; uint8_t v_binderInfo_1350_; lean_object* v___y_1351_; uint8_t v___y_1352_; 
v_binderName_1347_ = lean_ctor_get(v___y_1346_, 0);
v_binderType_1348_ = lean_ctor_get(v___y_1346_, 1);
v_body_1349_ = lean_ctor_get(v___y_1346_, 2);
v_binderInfo_1350_ = lean_ctor_get_uint8(v___y_1346_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1348_);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_binderType_1348_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1351_ = _res.v0;
v___y_1352_ = _res.v1;
}
if (v___y_1352_ == 0)
{
lean_object* v___y_1353_; uint8_t v___y_1354_; 
lean_inc_ref(v_body_1349_);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_body_1349_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1353_ = _res.v0;
v___y_1354_ = _res.v1;
}
if (v___y_1354_ == 0)
{
size_t v___x_1355_; size_t v___x_1356_; uint8_t v___x_1357_; 
v___x_1355_ = lean_ptr_addr(v_binderType_1348_);
v___x_1356_ = lean_ptr_addr(v___y_1351_);
v___x_1357_ = lean_usize_dec_eq(v___x_1355_, v___x_1356_);
if (v___x_1357_ == 0)
{
lean_object* v___x_1358_; 
lean_inc(v_binderName_1347_);
lean_dec_ref_known(v___y_1346_, 3);
v___x_1358_ = l_Lean_Expr_forallE___override(v_binderName_1347_, v___y_1351_, v___y_1353_, v_binderInfo_1350_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1358_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
size_t v___x_1361_; size_t v___x_1362_; uint8_t v___x_1363_; 
v___x_1361_ = lean_ptr_addr(v_body_1349_);
v___x_1362_ = lean_ptr_addr(v___y_1353_);
v___x_1363_ = lean_usize_dec_eq(v___x_1361_, v___x_1362_);
if (v___x_1363_ == 0)
{
lean_object* v___x_1364_; 
lean_inc(v_binderName_1347_);
lean_dec_ref_known(v___y_1346_, 3);
v___x_1364_ = l_Lean_Expr_forallE___override(v_binderName_1347_, v___y_1351_, v___y_1353_, v_binderInfo_1350_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1364_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
uint8_t v___x_1367_; 
v___x_1367_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1350_, v_binderInfo_1350_);
if (v___x_1367_ == 0)
{
lean_object* v___x_1368_; 
lean_inc(v_binderName_1347_);
lean_dec_ref_known(v___y_1346_, 3);
v___x_1368_ = l_Lean_Expr_forallE___override(v_binderName_1347_, v___y_1351_, v___y_1353_, v_binderInfo_1350_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1368_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
lean_dec(v___y_1353_);
lean_dec(v___y_1351_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___y_1346_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
}
}
}
else
{
lean_dec(v___y_1351_);
lean_dec_ref_known(v___y_1346_, 3);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1353_, v___y_1354_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1346_, 3);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1351_, v___y_1352_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_1373_; lean_object* v_binderType_1374_; lean_object* v_body_1375_; uint8_t v_binderInfo_1376_; lean_object* v___y_1377_; uint8_t v___y_1378_; 
v_binderName_1373_ = lean_ctor_get(v___y_1346_, 0);
v_binderType_1374_ = lean_ctor_get(v___y_1346_, 1);
v_body_1375_ = lean_ctor_get(v___y_1346_, 2);
v_binderInfo_1376_ = lean_ctor_get_uint8(v___y_1346_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1374_);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_binderType_1374_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1377_ = _res.v0;
v___y_1378_ = _res.v1;
}
if (v___y_1378_ == 0)
{
lean_object* v___y_1379_; uint8_t v___y_1380_; 
lean_inc_ref(v_body_1375_);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_body_1375_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1379_ = _res.v0;
v___y_1380_ = _res.v1;
}
if (v___y_1380_ == 0)
{
size_t v___x_1381_; size_t v___x_1382_; uint8_t v___x_1383_; 
v___x_1381_ = lean_ptr_addr(v_binderType_1374_);
v___x_1382_ = lean_ptr_addr(v___y_1377_);
v___x_1383_ = lean_usize_dec_eq(v___x_1381_, v___x_1382_);
if (v___x_1383_ == 0)
{
lean_object* v___x_1384_; 
lean_inc(v_binderName_1373_);
lean_dec_ref_known(v___y_1346_, 3);
v___x_1384_ = l_Lean_Expr_lam___override(v_binderName_1373_, v___y_1377_, v___y_1379_, v_binderInfo_1376_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1384_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
size_t v___x_1387_; size_t v___x_1388_; uint8_t v___x_1389_; 
v___x_1387_ = lean_ptr_addr(v_body_1375_);
v___x_1388_ = lean_ptr_addr(v___y_1379_);
v___x_1389_ = lean_usize_dec_eq(v___x_1387_, v___x_1388_);
if (v___x_1389_ == 0)
{
lean_object* v___x_1390_; 
lean_inc(v_binderName_1373_);
lean_dec_ref_known(v___y_1346_, 3);
v___x_1390_ = l_Lean_Expr_lam___override(v_binderName_1373_, v___y_1377_, v___y_1379_, v_binderInfo_1376_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1390_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
uint8_t v___x_1393_; 
v___x_1393_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1376_, v_binderInfo_1376_);
if (v___x_1393_ == 0)
{
lean_object* v___x_1394_; 
lean_inc(v_binderName_1373_);
lean_dec_ref_known(v___y_1346_, 3);
v___x_1394_ = l_Lean_Expr_lam___override(v_binderName_1373_, v___y_1377_, v___y_1379_, v_binderInfo_1376_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1394_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
lean_dec(v___y_1379_);
lean_dec(v___y_1377_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___y_1346_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
}
}
}
else
{
lean_dec(v___y_1377_);
lean_dec_ref_known(v___y_1346_, 3);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1379_, v___y_1380_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1346_, 3);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1377_, v___y_1378_};
return _res;
}
}
case 8:
{
lean_object* v_declName_1399_; lean_object* v_type_1400_; lean_object* v_value_1401_; lean_object* v_body_1402_; uint8_t v_nondep_1403_; lean_object* v___y_1404_; uint8_t v___y_1405_; 
v_declName_1399_ = lean_ctor_get(v___y_1346_, 0);
v_type_1400_ = lean_ctor_get(v___y_1346_, 1);
v_value_1401_ = lean_ctor_get(v___y_1346_, 2);
v_body_1402_ = lean_ctor_get(v___y_1346_, 3);
v_nondep_1403_ = lean_ctor_get_uint8(v___y_1346_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1400_);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_type_1400_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1404_ = _res.v0;
v___y_1405_ = _res.v1;
}
if (v___y_1405_ == 0)
{
lean_object* v___y_1406_; uint8_t v___y_1407_; 
lean_inc_ref(v_value_1401_);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_value_1401_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
if (v___y_1407_ == 0)
{
lean_object* v___y_1408_; uint8_t v___y_1409_; 
lean_inc_ref(v_body_1402_);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_body_1402_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1408_ = _res.v0;
v___y_1409_ = _res.v1;
}
if (v___y_1409_ == 0)
{
size_t v___x_1410_; size_t v___x_1411_; uint8_t v___x_1412_; 
v___x_1410_ = lean_ptr_addr(v_type_1400_);
v___x_1411_ = lean_ptr_addr(v___y_1404_);
v___x_1412_ = lean_usize_dec_eq(v___x_1410_, v___x_1411_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1413_; 
lean_inc(v_declName_1399_);
lean_dec_ref_known(v___y_1346_, 4);
v___x_1413_ = l_Lean_Expr_letE___override(v_declName_1399_, v___y_1404_, v___y_1406_, v___y_1408_, v_nondep_1403_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1413_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
size_t v___x_1416_; size_t v___x_1417_; uint8_t v___x_1418_; 
v___x_1416_ = lean_ptr_addr(v_value_1401_);
v___x_1417_ = lean_ptr_addr(v___y_1406_);
v___x_1418_ = lean_usize_dec_eq(v___x_1416_, v___x_1417_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; 
lean_inc(v_declName_1399_);
lean_dec_ref_known(v___y_1346_, 4);
v___x_1419_ = l_Lean_Expr_letE___override(v_declName_1399_, v___y_1404_, v___y_1406_, v___y_1408_, v_nondep_1403_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1419_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
size_t v___x_1422_; size_t v___x_1423_; uint8_t v___x_1424_; 
v___x_1422_ = lean_ptr_addr(v_body_1402_);
v___x_1423_ = lean_ptr_addr(v___y_1408_);
v___x_1424_ = lean_usize_dec_eq(v___x_1422_, v___x_1423_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1425_; 
lean_inc(v_declName_1399_);
lean_dec_ref_known(v___y_1346_, 4);
v___x_1425_ = l_Lean_Expr_letE___override(v_declName_1399_, v___y_1404_, v___y_1406_, v___y_1408_, v_nondep_1403_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1425_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
lean_dec(v___y_1408_);
lean_dec(v___y_1406_);
lean_dec(v___y_1404_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___y_1346_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
}
}
}
else
{
lean_dec(v___y_1406_);
lean_dec(v___y_1404_);
lean_dec_ref_known(v___y_1346_, 4);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1408_, v___y_1409_};
return _res;
}
}
else
{
lean_dec(v___y_1404_);
lean_dec_ref_known(v___y_1346_, 4);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1406_, v___y_1407_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1346_, 4);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1404_, v___y_1405_};
return _res;
}
}
case 5:
{
lean_object* v___x_1430_; uint8_t v___x_1431_; 
v___x_1430_ = l_Lean_Expr_getAppFn(v___y_1346_);
v___x_1431_ = l_Lean_Expr_isApp(v___y_1346_);
if (v___x_1431_ == 0)
{
lean_object* v___x_1432_; 
v___x_1432_ = ((lean_object*)(l_Lean_Meta_PProdN_unpack___redArg___closed__0));
v___y_1332_ = v___y_1346_;
v_f_1333_ = v___x_1430_;
v_args_1334_ = v___x_1432_;
goto v___jp_1331_;
}
else
{
lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1433_ = l_Lean_Expr_getAppNumArgs(v___y_1346_);
v___x_1434_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1433_, v___y_1346_);
lean_dec(v___x_1433_);
v___y_1332_ = v___y_1346_;
v_f_1333_ = v___x_1430_;
v_args_1334_ = v___x_1434_;
goto v___jp_1331_;
}
}
case 10:
{
lean_object* v_data_1435_; lean_object* v_expr_1436_; lean_object* v___y_1437_; uint8_t v___y_1438_; 
v_data_1435_ = lean_ctor_get(v___y_1346_, 0);
v_expr_1436_ = lean_ctor_get(v___y_1346_, 1);
lean_inc_ref(v_expr_1436_);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_expr_1436_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1437_ = _res.v0;
v___y_1438_ = _res.v1;
}
if (v___y_1438_ == 0)
{
size_t v___x_1439_; size_t v___x_1440_; uint8_t v___x_1441_; 
v___x_1439_ = lean_ptr_addr(v_expr_1436_);
v___x_1440_ = lean_ptr_addr(v___y_1437_);
v___x_1441_ = lean_usize_dec_eq(v___x_1439_, v___x_1440_);
if (v___x_1441_ == 0)
{
lean_object* v___x_1442_; 
lean_inc(v_data_1435_);
lean_dec_ref_known(v___y_1346_, 2);
v___x_1442_ = l_Lean_Expr_mdata___override(v_data_1435_, v___y_1437_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1442_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
lean_dec(v___y_1437_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___y_1346_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
}
else
{
lean_dec_ref_known(v___y_1346_, 2);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1437_, v___y_1438_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1447_; lean_object* v_idx_1448_; lean_object* v_struct_1449_; lean_object* v___y_1450_; uint8_t v___y_1451_; 
v_typeName_1447_ = lean_ctor_get(v___y_1346_, 0);
v_idx_1448_ = lean_ctor_get(v___y_1346_, 1);
v_struct_1449_ = lean_ctor_get(v___y_1346_, 2);
lean_inc_ref(v_struct_1449_);
lean_inc_ref(v_post_1320_);
lean_inc_ref(v_pre_1318_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1318_, v_post_1320_, v_struct_1449_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v___y_1450_ = _res.v0;
v___y_1451_ = _res.v1;
}
if (v___y_1451_ == 0)
{
size_t v___x_1452_; size_t v___x_1453_; uint8_t v___x_1454_; 
v___x_1452_ = lean_ptr_addr(v_struct_1449_);
v___x_1453_ = lean_ptr_addr(v___y_1450_);
v___x_1454_ = lean_usize_dec_eq(v___x_1452_, v___x_1453_);
if (v___x_1454_ == 0)
{
lean_object* v___x_1455_; 
lean_inc(v_idx_1448_);
lean_inc(v_typeName_1447_);
lean_dec_ref_known(v___y_1346_, 3);
v___x_1455_ = l_Lean_Expr_proj___override(v_typeName_1447_, v_idx_1448_, v___y_1450_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___x_1455_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
else
{
lean_dec(v___y_1450_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___y_1346_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
}
else
{
lean_dec_ref_known(v___y_1346_, 3);
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_pre_1318_);
struct lean_results_1 _res = {v___y_1450_, v___y_1451_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1318_, v_post_1320_, v___y_1346_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
}
}
}
}
else
{
lean_object* v_a_1471_; uint8_t v_tag_1472_; 
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_e_1319_);
lean_dec_ref(v_pre_1318_);
v_a_1471_ = lean_ctor_get(v___x_1329_, 0);
lean_inc(v_a_1471_);
lean_dec_ref_known(v___x_1329_, 1);
v_tag_1472_ = 1;
struct lean_results_1 _res = {v_a_1471_, v_tag_1472_};
return _res;
}
}
else
{
uint8_t v_tag_1473_; 
lean_dec_ref(v_post_1320_);
lean_dec_ref(v_e_1319_);
lean_dec_ref(v_pre_1318_);
v_tag_1473_ = 1;
struct lean_results_1 _res = {v___y_1327_, v_tag_1473_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__1___boxed(lean_object* v___x_1474_, lean_object* v_pre_1475_, lean_object* v_e_1476_, lean_object* v_post_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v_res_1484_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__1(v___x_1474_, v_pre_1475_, v_e_1476_, v_post_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_);
v_res_1484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1484_, 0, _res.v0);
}
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
return v_res_1484_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(lean_object* v_pre_1485_, lean_object* v_post_1486_, lean_object* v_e_1487_, lean_object* v_a_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
lean_object* v___x_1494_; lean_object* v___y_1495_; uint8_t v___y_1496_; 
lean_inc(v_a_1488_);
v___x_1494_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1494_, 0, lean_box(0));
lean_closure_set(v___x_1494_, 1, lean_box(0));
lean_closure_set(v___x_1494_, 2, v_a_1488_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__0(lean_box(0), v___x_1494_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
v___y_1495_ = _res.v0;
v___y_1496_ = _res.v1;
}
if (v___y_1496_ == 0)
{
lean_object* v___x_1497_; 
v___x_1497_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1___redArg(v___y_1495_, v_e_1487_);
lean_dec(v___y_1495_);
if (!lean_is_scalar(v___x_1497_))
{
lean_object* v_val_1507_; uint8_t v_tag_1508_; 
lean_dec_ref(v_e_1487_);
lean_dec_ref(v_post_1486_);
lean_dec_ref(v_pre_1485_);
v_val_1507_ = lean_ctor_get(v___x_1497_, 0);
lean_inc(v_val_1507_);
lean_dec_ref_known(v___x_1497_, 1);
v_tag_1508_ = 0;
struct lean_results_1 _res = {v_val_1507_, v_tag_1508_};
return _res;
}
else
{
lean_object* v___x_1498_; lean_object* v___f_1499_; lean_object* v___y_1500_; uint8_t v___y_1501_; 
v___x_1498_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_1487_);
v___f_1499_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__1___boxed), 10, 4);
lean_closure_set(v___f_1499_, 0, v___x_1498_);
lean_closure_set(v___f_1499_, 1, v_pre_1485_);
lean_closure_set(v___f_1499_, 2, v_e_1487_);
lean_closure_set(v___f_1499_, 3, v_post_1486_);
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4___redArg(v___f_1499_, v_a_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
v___y_1500_ = _res.v0;
v___y_1501_ = _res.v1;
}
if (v___y_1501_ == 0)
{
lean_object* v___f_1502_; lean_object* v___y_1503_; uint8_t v___y_1504_; 
lean_inc(v___y_1500_);
lean_inc(v_a_1488_);
v___f_1502_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1502_, 0, v_a_1488_);
lean_closure_set(v___f_1502_, 1, v_e_1487_);
lean_closure_set(v___f_1502_, 2, v___y_1500_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___lam__0(lean_box(0), v___f_1502_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
v___y_1503_ = _res.v0;
v___y_1504_ = _res.v1;
}
if (v___y_1504_ == 0)
{
uint8_t v_tag_1505_; 
lean_dec(v___y_1503_);
v_tag_1505_ = 0;
struct lean_results_1 _res = {v___y_1500_, v_tag_1505_};
return _res;
}
else
{
uint8_t v_tag_1506_; 
lean_dec(v___y_1500_);
v_tag_1506_ = 1;
struct lean_results_1 _res = {v___y_1503_, v_tag_1506_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1487_);
struct lean_results_1 _res = {v___y_1500_, v___y_1501_};
return _res;
}
}
}
else
{
uint8_t v_tag_1509_; 
lean_dec_ref(v_e_1487_);
lean_dec_ref(v_post_1486_);
lean_dec_ref(v_pre_1485_);
v_tag_1509_ = 1;
struct lean_results_1 _res = {v___y_1495_, v_tag_1509_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(lean_object* v_pre_1510_, lean_object* v_post_1511_, lean_object* v_e_1512_, lean_object* v_a_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_){
_start:
{
lean_object* v___x_1519_; 
lean_inc_ref(v_post_1511_);
lean_inc(v___y_1517_);
lean_inc_ref(v___y_1516_);
lean_inc(v___y_1515_);
lean_inc_ref(v___y_1514_);
lean_inc_ref(v_e_1512_);
v___x_1519_ = lean_apply_6(v_post_1511_, v_e_1512_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, lean_box(0));
if (lean_ptr_tag(v___x_1519_) == 0)
{
lean_object* v_a_1520_; 
v_a_1520_ = lean_ctor_get(v___x_1519_, 0);
lean_inc(v_a_1520_);
lean_dec_ref_known(v___x_1519_, 1);
switch(lean_obj_tag(v_a_1520_))
{
case 0:
{
lean_object* v_e_1521_; uint8_t v_tag_1522_; 
lean_dec_ref(v_e_1512_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_e_1521_ = lean_ctor_get(v_a_1520_, 0);
lean_inc_ref(v_e_1521_);
lean_dec_ref_known(v_a_1520_, 1);
v_tag_1522_ = 0;
struct lean_results_1 _res = {v_e_1521_, v_tag_1522_};
return _res;
}
case 1:
{
lean_object* v_e_1523_; 
lean_dec_ref(v_e_1512_);
v_e_1523_ = lean_ctor_get(v_a_1520_, 0);
lean_inc_ref(v_e_1523_);
lean_dec_ref_known(v_a_1520_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1510_, v_post_1511_, v_e_1523_, v_a_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_);
}
case 2:
{
lean_object* v_e_x3f_1526_; 
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_e_x3f_1526_ = lean_ctor_get(v_a_1520_, 0);
lean_inc(v_e_x3f_1526_);
lean_dec_ref_known(v_a_1520_, 1);
if (!lean_is_scalar(v_e_x3f_1526_))
{
lean_object* v_val_1528_; uint8_t v_tag_1529_; 
lean_dec_ref(v_e_1512_);
v_val_1528_ = lean_ctor_get(v_e_x3f_1526_, 0);
lean_inc(v_val_1528_);
lean_dec_ref_known(v_e_x3f_1526_, 1);
v_tag_1529_ = 0;
struct lean_results_1 _res = {v_val_1528_, v_tag_1529_};
return _res;
}
else
{
uint8_t v_tag_1527_; 
v_tag_1527_ = 0;
struct lean_results_1 _res = {v_e_1512_, v_tag_1527_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_1530_; uint8_t v_tag_1531_; 
lean_dec_ref(v_e_1512_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_a_1530_ = lean_ctor_get(v___x_1519_, 0);
lean_inc(v_a_1530_);
lean_dec_ref_known(v___x_1519_, 1);
v_tag_1531_ = 1;
struct lean_results_1 _res = {v_a_1530_, v_tag_1531_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_1532_, lean_object* v_post_1533_, lean_object* v_e_1534_, lean_object* v_a_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_){
_start:
{
lean_object* v_res_1541_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__2(v_pre_1532_, v_post_1533_, v_e_1534_, v_a_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_);
v_res_1541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1541_, 0, _res.v0);
}
lean_dec(v___y_1539_);
lean_dec_ref(v___y_1538_);
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec(v_a_1535_);
return v_res_1541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_1542_, lean_object* v_post_1543_, lean_object* v_sz_1544_, lean_object* v_i_1545_, lean_object* v_bs_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_){
_start:
{
size_t v_sz_boxed_1553_; size_t v_i_boxed_1554_; lean_object* v_res_1555_; 
v_sz_boxed_1553_ = lean_unbox_usize(v_sz_1544_);
lean_dec(v_sz_1544_);
v_i_boxed_1554_ = lean_unbox_usize(v_i_1545_);
lean_dec(v_i_1545_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__3(v_pre_1542_, v_post_1543_, v_sz_boxed_1553_, v_i_boxed_1554_, v_bs_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_);
v_res_1555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1555_, 0, _res.v0);
}
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1548_);
lean_dec(v___y_1547_);
return v_res_1555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0___boxed(lean_object* v_pre_1556_, lean_object* v_post_1557_, lean_object* v_e_1558_, lean_object* v_a_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_){
_start:
{
lean_object* v_res_1565_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1556_, v_post_1557_, v_e_1558_, v_a_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_);
v_res_1565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1565_, 0, _res.v0);
}
lean_dec(v___y_1563_);
lean_dec_ref(v___y_1562_);
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1560_);
lean_dec(v_a_1559_);
return v_res_1565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___lam__0(lean_object* v_00_u03b1_1566_, lean_object* v_x_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_){
_start:
{
lean_object* v___x_1573_; uint8_t v_tag_1574_; 
v___x_1573_ = lean_apply_1(v_x_1567_, lean_box(0));
v_tag_1574_ = 0;
struct lean_results_1 _res = {v___x_1573_, v_tag_1574_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1575_, lean_object* v_x_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_){
_start:
{
lean_object* v_res_1582_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___lam__0(v_00_u03b1_1575_, v_x_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_);
v_res_1582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1582_, 0, _res.v0);
}
lean_dec(v___y_1580_);
lean_dec_ref(v___y_1579_);
lean_dec(v___y_1578_);
lean_dec_ref(v___y_1577_);
return v_res_1582_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; 
v___x_1583_ = lean_box(0);
v___x_1584_ = lean_unsigned_to_nat(16u);
v___x_1585_ = lean_mk_array(v___x_1584_, v___x_1583_);
return v___x_1585_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1586_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__0);
v___x_1587_ = lean_unsigned_to_nat(0u);
v___x_1588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1587_);
lean_ctor_set(v___x_1588_, 1, v___x_1586_);
return v___x_1588_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1589_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__1, &l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__1_once, _init_l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__1);
v___x_1590_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1590_, 0, lean_box(0));
lean_closure_set(v___x_1590_, 1, lean_box(0));
lean_closure_set(v___x_1590_, 2, v___x_1589_);
return v___x_1590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0(lean_object* v_input_1591_, lean_object* v_pre_1592_, lean_object* v_post_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
lean_object* v___x_1599_; lean_object* v___y_1600_; uint8_t v___y_1601_; lean_object* v___y_1602_; uint8_t v___y_1603_; 
v___x_1599_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___closed__2);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___lam__0(lean_box(0), v___x_1599_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
v___y_1600_ = _res.v0;
v___y_1601_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0(v_pre_1592_, v_post_1593_, v_input_1591_, v___y_1600_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
v___y_1602_ = _res.v0;
v___y_1603_ = _res.v1;
}
if (v___y_1603_ == 0)
{
lean_object* v___x_1604_; lean_object* v___y_1605_; uint8_t v___y_1606_; uint8_t v_tag_1607_; 
v___x_1604_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1604_, 0, lean_box(0));
lean_closure_set(v___x_1604_, 1, lean_box(0));
lean_closure_set(v___x_1604_, 2, v___y_1600_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___lam__0(lean_box(0), v___x_1604_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
v___y_1605_ = _res.v0;
v___y_1606_ = _res.v1;
}
lean_dec(v___y_1605_);
v_tag_1607_ = 0;
struct lean_results_1 _res = {v___y_1602_, v_tag_1607_};
return _res;
}
else
{
lean_dec(v___y_1600_);
struct lean_results_1 _res = {v___y_1602_, v___y_1603_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0___boxed(lean_object* v_input_1608_, lean_object* v_pre_1609_, lean_object* v_post_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_){
_start:
{
lean_object* v_res_1616_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0(v_input_1608_, v_pre_1609_, v_post_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_);
v_res_1616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1616_, 0, _res.v0);
}
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
return v_res_1616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_PProdN_reduceProjs(lean_object* v_e_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_){
_start:
{
lean_object* v___f_1625_; lean_object* v___f_1626_; 
v___f_1625_ = ((lean_object*)(l_Lean_Meta_PProdN_reduceProjs___closed__0));
v___f_1626_ = ((lean_object*)(l_Lean_Meta_PProdN_reduceProjs___closed__1));
return l_Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0(v_e_1619_, v___f_1625_, v___f_1626_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_PProdN_reduceProjs___boxed(lean_object* v_e_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_){
_start:
{
lean_object* v_res_1635_; 
{
struct lean_results_1 _res = l_Lean_Meta_PProdN_reduceProjs(v_e_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_);
v_res_1635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1635_, 0, _res.v0);
}
lean_dec(v_a_1633_);
lean_dec_ref(v_a_1632_);
lean_dec(v_a_1631_);
lean_dec_ref(v_a_1630_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1636_, lean_object* v_m_1637_, lean_object* v_a_1638_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1___redArg(v_m_1637_, v_a_1638_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1640_, lean_object* v_m_1641_, lean_object* v_a_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1(v_00_u03b2_1640_, v_m_1641_, v_a_1642_);
lean_dec_ref(v_a_1642_);
lean_dec_ref(v_m_1641_);
return v_res_1643_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_1644_, lean_object* v_ref_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1645_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1651_, lean_object* v_ref_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_){
_start:
{
lean_object* v_res_1656_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_1651_, v_ref_1652_, v___y_1653_, v___y_1654_);
v_res_1656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1656_, 0, _res.v0);
}
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
return v_res_1656_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
lean_object* v_res_1667_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_1663_, v___y_1664_, v___y_1665_);
v_res_1667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1667_, 0, _res.v0);
}
lean_dec(v___y_1665_);
lean_dec_ref(v___y_1664_);
return v_res_1667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_1668_, lean_object* v_x_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4___redArg(v_x_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_1678_, lean_object* v_x_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
lean_object* v_res_1686_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__4(v_00_u03b1_1678_, v_x_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_);
v_res_1686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1686_, 0, _res.v0);
}
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
return v_res_1686_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_1687_, lean_object* v_m_1688_, lean_object* v_a_1689_, lean_object* v_b_1690_){
_start:
{
lean_object* v___x_1691_; 
v___x_1691_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5___redArg(v_m_1688_, v_a_1689_, v_b_1690_);
return v___x_1691_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1692_, lean_object* v_a_1693_, lean_object* v_x_1694_){
_start:
{
lean_object* v___x_1695_; 
v___x_1695_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1693_, v_x_1694_);
return v___x_1695_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1696_, lean_object* v_a_1697_, lean_object* v_x_1698_){
_start:
{
lean_object* v_res_1699_; 
v_res_1699_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_1696_, v_a_1697_, v_x_1698_);
lean_dec(v_x_1698_);
lean_dec_ref(v_a_1697_);
return v_res_1699_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_1700_, lean_object* v_a_1701_, lean_object* v_x_1702_){
_start:
{
uint8_t v___x_1703_; 
v___x_1703_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1701_, v_x_1702_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1704_, lean_object* v_a_1705_, lean_object* v_x_1706_){
_start:
{
uint8_t v_res_1707_; lean_object* v_r_1708_; 
v_res_1707_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_1704_, v_a_1705_, v_x_1706_);
lean_dec(v_x_1706_);
lean_dec_ref(v_a_1705_);
v_r_1708_ = lean_box(v_res_1707_);
return v_r_1708_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_1709_, lean_object* v_data_1710_){
_start:
{
lean_object* v___x_1711_; 
v___x_1711_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10___redArg(v_data_1710_);
return v___x_1711_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_1712_, lean_object* v_a_1713_, lean_object* v_b_1714_, lean_object* v_x_1715_){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1713_, v_b_1714_, v_x_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_1717_, lean_object* v_i_1718_, lean_object* v_source_1719_, lean_object* v_target_1720_){
_start:
{
lean_object* v___x_1721_; 
v___x_1721_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_1718_, v_source_1719_, v_target_1720_);
return v___x_1721_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_1722_, lean_object* v_x_1723_, lean_object* v_x_1724_){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_PProdN_reduceProjs_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_1723_, v_x_1724_);
return v___x_1725_;
}
}
lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_PProdN(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_PProdN(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_PProdN(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_PProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_PProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_PProdN(builtin);
}
#ifdef __cplusplus
}
#endif
