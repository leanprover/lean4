// Lean compiler output
// Module: Lean.Compiler.LCNF.Internalize
// Imports: public import Lean.Compiler.LCNF.Bind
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
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_erasedExpr;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_findParam_x3f___redArg(uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_anyExpr;
lean_object* l_Lean_Expr_fvar___override(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addParam(uint8_t, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg(lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateTypeImp(uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateFVarImp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateResetImp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateReuseImp___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateBoxImp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateUnboxImp___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateIsSharedImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addFunDecl(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkReturnErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCodeDecl_default___redArg();
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_liftIOCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadStateOfOfMonadLiftTST___redArg(lean_object*);
lean_object* l_instMonadStateOfOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadStateOfOfMonadLift___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadStateOfMonadStateOf___redArg(lean_object*);
lean_object* l_modify(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(uint8_t, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_CompilerM_run___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_InternalizeM_run___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_InternalizeM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_InternalizeM_run(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_InternalizeM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg();
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___boxed(lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_liftIOCore___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__3_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__5_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__5_value),((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__4_value)} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__6_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__6_value),((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__3_value)} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__7_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__7_value),((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__2_value)} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__8_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__8_value),((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__1_value)} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__9_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__9_value),((lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__0_value)} };
static const lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__10_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__11;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg();
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 92, .m_capacity = 92, .m_length = 91, .m_data = "_private.Lean.Compiler.LCNF.Internalize.0.Lean.Compiler.LCNF.Internalize.internalizeExpr.go"};
static const lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Compiler.LCNF.Internalize"};
static const lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_goApp(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_goApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeArg(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeArgs_spec__0(uint8_t, size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeArgs(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeLetValue(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeLetDecl(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0(uint8_t, size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeCode_spec__2(uint8_t, size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeCode(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeFunDecl(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeCode_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "Lean.Compiler.LCNF.Internalize.internalizeCodeDecl"};
static const lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__3;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__4;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__5;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__6;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__7;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__8;
static lean_once_cell_t l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_internalize(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_internalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_internalize(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_internalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0(uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_cleanup___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_cleanup___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_cleanup___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_cleanup___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_cleanup(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cleanup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normalizeFVarIds___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normalizeFVarIds___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_normalizeFVarIds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_uniq"};
static const lean_object* l_Lean_Compiler_LCNF_normalizeFVarIds___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_normalizeFVarIds___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_normalizeFVarIds___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_normalizeFVarIds___closed__0_value),LEAN_SCALAR_PTR_LITERAL(237, 141, 162, 170, 202, 74, 55, 55)}};
static const lean_object* l_Lean_Compiler_LCNF_normalizeFVarIds___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_normalizeFVarIds___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_normalizeFVarIds___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_normalizeFVarIds___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_normalizeFVarIds___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_normalizeFVarIds___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normalizeFVarIds(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normalizeFVarIds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_InternalizeM_run___redArg(lean_object* v_x_1_, lean_object* v_state_2_, uint8_t v_ctx_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_9_ = lean_st_mk_ref(v_state_2_);
v___x_10_ = lean_box(v_ctx_3_);
lean_inc(v_a_7_);
lean_inc_ref(v_a_6_);
lean_inc(v_a_5_);
lean_inc_ref(v_a_4_);
lean_inc(v___x_9_);
v___x_11_ = lean_apply_7(v_x_1_, v___x_10_, v___x_9_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, lean_box(0));
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v_a_12_; lean_object* v___x_13_; lean_object* v___x_14_; uint8_t v_tag_15_; 
v_a_12_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_12_);
lean_dec_ref_known(v___x_11_, 1);
v___x_13_ = lean_st_ref_get(v___x_9_);
lean_dec(v___x_9_);
v___x_14_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_14_, 0, v_a_12_);
lean_ctor_set(v___x_14_, 1, v___x_13_);
v_tag_15_ = 0;
struct lean_results_1 _res = {v___x_14_, v_tag_15_};
return _res;
}
else
{
lean_object* v_a_16_; uint8_t v_tag_17_; 
lean_dec(v___x_9_);
v_a_16_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_16_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_17_ = 1;
struct lean_results_1 _res = {v_a_16_, v_tag_17_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_InternalizeM_run___redArg___boxed(lean_object* v_x_18_, lean_object* v_state_19_, lean_object* v_ctx_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
uint8_t v_ctx_boxed_26_; lean_object* v_res_27_; 
v_ctx_boxed_26_ = lean_unbox(v_ctx_20_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_InternalizeM_run___redArg(v_x_18_, v_state_19_, v_ctx_boxed_26_, v_a_21_, v_a_22_, v_a_23_, v_a_24_);
v_res_27_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_27_, 0, _res.v0);
}
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
return v_res_27_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_InternalizeM_run(uint8_t v_pu_28_, lean_object* v_00_u03b1_29_, lean_object* v_x_30_, lean_object* v_state_31_, uint8_t v_ctx_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_38_ = lean_st_mk_ref(v_state_31_);
v___x_39_ = lean_box(v_ctx_32_);
lean_inc(v_a_36_);
lean_inc_ref(v_a_35_);
lean_inc(v_a_34_);
lean_inc_ref(v_a_33_);
lean_inc(v___x_38_);
v___x_40_ = lean_apply_7(v_x_30_, v___x_39_, v___x_38_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, lean_box(0));
if (lean_ptr_tag(v___x_40_) == 0)
{
lean_object* v_a_41_; lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v_tag_44_; 
v_a_41_ = lean_ctor_get(v___x_40_, 0);
lean_inc(v_a_41_);
lean_dec_ref_known(v___x_40_, 1);
v___x_42_ = lean_st_ref_get(v___x_38_);
lean_dec(v___x_38_);
v___x_43_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_43_, 0, v_a_41_);
lean_ctor_set(v___x_43_, 1, v___x_42_);
v_tag_44_ = 0;
struct lean_results_1 _res = {v___x_43_, v_tag_44_};
return _res;
}
else
{
lean_object* v_a_45_; uint8_t v_tag_46_; 
lean_dec(v___x_38_);
v_a_45_ = lean_ctor_get(v___x_40_, 0);
lean_inc(v_a_45_);
lean_dec_ref_known(v___x_40_, 1);
v_tag_46_ = 1;
struct lean_results_1 _res = {v_a_45_, v_tag_46_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_InternalizeM_run___boxed(lean_object* v_pu_47_, lean_object* v_00_u03b1_48_, lean_object* v_x_49_, lean_object* v_state_50_, lean_object* v_ctx_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
uint8_t v_pu_boxed_57_; uint8_t v_ctx_boxed_58_; lean_object* v_res_59_; 
v_pu_boxed_57_ = lean_unbox(v_pu_47_);
v_ctx_boxed_58_ = lean_unbox(v_ctx_51_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_InternalizeM_run(v_pu_boxed_57_, v_00_u03b1_48_, v_x_49_, v_state_50_, v_ctx_boxed_58_, v_a_52_, v_a_53_, v_a_54_, v_a_55_);
v_res_59_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_59_, 0, _res.v0);
}
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
lean_dec(v_a_53_);
lean_dec_ref(v_a_52_);
return v_res_59_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27___redArg(lean_object* v_x_60_, lean_object* v_state_61_, uint8_t v_ctx_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_68_ = lean_st_mk_ref(v_state_61_);
v___x_69_ = lean_box(v_ctx_62_);
lean_inc(v_a_66_);
lean_inc_ref(v_a_65_);
lean_inc(v_a_64_);
lean_inc_ref(v_a_63_);
lean_inc(v___x_68_);
v___x_70_ = lean_apply_7(v_x_60_, v___x_69_, v___x_68_, v_a_63_, v_a_64_, v_a_65_, v_a_66_, lean_box(0));
if (lean_ptr_tag(v___x_70_) == 0)
{
lean_object* v_a_71_; lean_object* v___x_72_; uint8_t v_tag_73_; 
v_a_71_ = lean_ctor_get(v___x_70_, 0);
lean_inc(v_a_71_);
lean_dec_ref_known(v___x_70_, 1);
v___x_72_ = lean_st_ref_get(v___x_68_);
lean_dec(v___x_68_);
lean_dec(v___x_72_);
v_tag_73_ = 0;
struct lean_results_1 _res = {v_a_71_, v_tag_73_};
return _res;
}
else
{
lean_dec(v___x_68_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_70_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_70_);
lean_dec_ref(v___x_70_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27___redArg___boxed(lean_object* v_x_74_, lean_object* v_state_75_, lean_object* v_ctx_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_){
_start:
{
uint8_t v_ctx_boxed_82_; lean_object* v_res_83_; 
v_ctx_boxed_82_ = lean_unbox(v_ctx_76_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27___redArg(v_x_74_, v_state_75_, v_ctx_boxed_82_, v_a_77_, v_a_78_, v_a_79_, v_a_80_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec(v_a_80_);
lean_dec_ref(v_a_79_);
lean_dec(v_a_78_);
lean_dec_ref(v_a_77_);
return v_res_83_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27(uint8_t v_pu_84_, lean_object* v_00_u03b1_85_, lean_object* v_x_86_, lean_object* v_state_87_, uint8_t v_ctx_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = lean_st_mk_ref(v_state_87_);
v___x_95_ = lean_box(v_ctx_88_);
lean_inc(v_a_92_);
lean_inc_ref(v_a_91_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc(v___x_94_);
v___x_96_ = lean_apply_7(v_x_86_, v___x_95_, v___x_94_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, lean_box(0));
if (lean_ptr_tag(v___x_96_) == 0)
{
lean_object* v_a_97_; lean_object* v___x_98_; uint8_t v_tag_99_; 
v_a_97_ = lean_ctor_get(v___x_96_, 0);
lean_inc(v_a_97_);
lean_dec_ref_known(v___x_96_, 1);
v___x_98_ = lean_st_ref_get(v___x_94_);
lean_dec(v___x_94_);
lean_dec(v___x_98_);
v_tag_99_ = 0;
struct lean_results_1 _res = {v_a_97_, v_tag_99_};
return _res;
}
else
{
lean_dec(v___x_94_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_96_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_96_);
lean_dec_ref(v___x_96_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27___boxed(lean_object* v_pu_100_, lean_object* v_00_u03b1_101_, lean_object* v_x_102_, lean_object* v_state_103_, lean_object* v_ctx_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
uint8_t v_pu_boxed_110_; uint8_t v_ctx_boxed_111_; lean_object* v_res_112_; 
v_pu_boxed_110_ = lean_unbox(v_pu_100_);
v_ctx_boxed_111_ = lean_unbox(v_ctx_104_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_InternalizeM_run_x27(v_pu_boxed_110_, v_00_u03b1_101_, v_x_102_, v_state_103_, v_ctx_boxed_111_, v_a_105_, v_a_106_, v_a_107_, v_a_108_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
return v_res_112_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___redArg(lean_object* v_binderName_113_, uint8_t v_a_114_, lean_object* v_a_115_){
_start:
{
if (lean_obj_tag(v_binderName_113_) == 2)
{
lean_object* v_pre_117_; lean_object* v___x_118_; lean_object* v_lctx_119_; lean_object* v_nextIdx_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_132_; 
v_pre_117_ = lean_ctor_get(v_binderName_113_, 0);
lean_inc(v_pre_117_);
lean_dec_ref_known(v_binderName_113_, 2);
v___x_118_ = lean_st_ref_take(v_a_115_);
v_lctx_119_ = lean_ctor_get(v___x_118_, 0);
v_nextIdx_120_ = lean_ctor_get(v___x_118_, 1);
v_isSharedCheck_132_ = !lean_is_exclusive(v___x_118_);
if (v_isSharedCheck_132_ == 0)
{
v___x_122_ = v___x_118_;
v_isShared_123_ = v_isSharedCheck_132_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_nextIdx_120_);
lean_inc(v_lctx_119_);
lean_dec(v___x_118_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_132_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_127_; 
v___x_124_ = lean_unsigned_to_nat(1u);
v___x_125_ = lean_nat_add(v_nextIdx_120_, v___x_124_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 1, v___x_125_);
v___x_127_ = v___x_122_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v_lctx_119_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v___x_125_);
v___x_127_ = v_reuseFailAlloc_131_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v_tag_130_; 
v___x_128_ = lean_st_ref_put(v_a_115_, v___x_127_);
v___x_129_ = l_Lean_Name_num___override(v_pre_117_, v_nextIdx_120_);
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
}
}
else
{
if (v_a_114_ == 0)
{
uint8_t v_tag_133_; 
v_tag_133_ = 0;
struct lean_results_1 _res = {v_binderName_113_, v_tag_133_};
return _res;
}
else
{
lean_object* v___x_134_; lean_object* v_lctx_135_; lean_object* v_nextIdx_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_148_; 
v___x_134_ = lean_st_ref_take(v_a_115_);
v_lctx_135_ = lean_ctor_get(v___x_134_, 0);
v_nextIdx_136_ = lean_ctor_get(v___x_134_, 1);
v_isSharedCheck_148_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_148_ == 0)
{
v___x_138_ = v___x_134_;
v_isShared_139_ = v_isSharedCheck_148_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_nextIdx_136_);
lean_inc(v_lctx_135_);
lean_dec(v___x_134_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_148_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_143_; 
v___x_140_ = lean_unsigned_to_nat(1u);
v___x_141_ = lean_nat_add(v_nextIdx_136_, v___x_140_);
if (v_isShared_139_ == 0)
{
lean_ctor_set(v___x_138_, 1, v___x_141_);
v___x_143_ = v___x_138_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v_lctx_135_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v___x_141_);
v___x_143_ = v_reuseFailAlloc_147_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v_tag_146_; 
v___x_144_ = lean_st_ref_put(v_a_115_, v___x_143_);
v___x_145_ = l_Lean_Name_num___override(v_binderName_113_, v_nextIdx_136_);
v_tag_146_ = 0;
struct lean_results_1 _res = {v___x_145_, v_tag_146_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___redArg___boxed(lean_object* v_binderName_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_){
_start:
{
uint8_t v_a_boxed_153_; lean_object* v_res_154_; 
v_a_boxed_153_ = lean_unbox(v_a_150_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___redArg(v_binderName_149_, v_a_boxed_153_, v_a_151_);
v_res_154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_154_, 0, _res.v0);
}
lean_dec(v_a_151_);
return v_res_154_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName(uint8_t v_pu_155_, lean_object* v_binderName_156_, uint8_t v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
return l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___redArg(v_binderName_156_, v_a_157_, v_a_160_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___boxed(lean_object* v_pu_166_, lean_object* v_binderName_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_){
_start:
{
uint8_t v_pu_boxed_175_; uint8_t v_a_boxed_176_; lean_object* v_res_177_; 
v_pu_boxed_175_ = lean_unbox(v_pu_166_);
v_a_boxed_176_ = lean_unbox(v_a_168_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName(v_pu_boxed_175_, v_binderName_167_, v_a_boxed_176_, v_a_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_);
v_res_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_177_, 0, _res.v0);
}
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
lean_dec(v_a_169_);
return v_res_177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___lam__0(uint8_t v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
lean_object* v___x_185_; uint8_t v_tag_186_; 
v___x_185_ = lean_st_ref_get(v___y_179_);
v_tag_186_ = 0;
struct lean_results_1 _res = {v___x_185_, v_tag_186_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___lam__0___boxed(lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
uint8_t v___y_176__boxed_194_; lean_object* v_res_195_; 
v___y_176__boxed_194_ = lean_unbox(v___y_187_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___lam__0(v___y_176__boxed_194_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_);
v_res_195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_195_, 0, _res.v0);
}
lean_dec(v___y_192_);
lean_dec_ref(v___y_191_);
lean_dec(v___y_190_);
lean_dec_ref(v___y_189_);
lean_dec(v___y_188_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg(){
_start:
{
lean_object* v___f_198_; 
v___f_198_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___closed__0));
return v___f_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___boxed(lean_object* v___dummy_199_){
_start:
{
lean_object* v_res_200_; 
v_res_200_ = l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg();
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue(uint8_t v_pu_201_){
_start:
{
lean_object* v___f_202_; 
v___f_202_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___redArg___closed__0));
return v___f_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue___boxed(lean_object* v_pu_203_){
_start:
{
uint8_t v_pu_boxed_204_; lean_object* v_res_205_; 
v_pu_boxed_204_ = lean_unbox(v_pu_203_);
v_res_205_ = l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstInternalizeMTrue(v_pu_boxed_204_);
return v_res_205_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__11(void){
_start:
{
lean_object* v___f_227_; lean_object* v___x_228_; 
v___f_227_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__10));
v___x_228_ = l_StateRefT_x27_instMonadStateOfOfMonadLiftTST___redArg(v___f_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg(){
_start:
{
lean_object* v___f_230_; lean_object* v___x_231_; lean_object* v_get_232_; lean_object* v_set_233_; lean_object* v_modifyGet_234_; lean_object* v___f_235_; lean_object* v___f_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v___f_230_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__0));
v___x_231_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__11, &l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__11_once, _init_l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___closed__11);
v_get_232_ = lean_ctor_get(v___x_231_, 0);
v_set_233_ = lean_ctor_get(v___x_231_, 1);
v_modifyGet_234_ = lean_ctor_get(v___x_231_, 2);
lean_inc(v_set_233_);
v___f_235_ = lean_alloc_closure((void*)(l_instMonadStateOfOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_235_, 0, v_set_233_);
lean_closure_set(v___f_235_, 1, v___f_230_);
lean_inc(v_modifyGet_234_);
v___f_236_ = lean_alloc_closure((void*)(l_instMonadStateOfOfMonadLift___redArg___lam__1), 4, 2);
lean_closure_set(v___f_236_, 0, v_modifyGet_234_);
lean_closure_set(v___f_236_, 1, v___f_230_);
lean_inc(v_get_232_);
v___x_237_ = lean_alloc_closure((void*)(l_ReaderT_instMonadLift___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___x_237_, 0, lean_box(0));
lean_closure_set(v___x_237_, 1, v_get_232_);
v___x_238_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
lean_ctor_set(v___x_238_, 1, v___f_235_);
lean_ctor_set(v___x_238_, 2, v___f_236_);
v___x_239_ = l_instMonadStateOfMonadStateOf___redArg(v___x_238_);
v___x_240_ = lean_alloc_closure((void*)(l_modify), 4, 3);
lean_closure_set(v___x_240_, 0, lean_box(0));
lean_closure_set(v___x_240_, 1, lean_box(0));
lean_closure_set(v___x_240_, 2, v___x_239_);
return v___x_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg___boxed(lean_object* v___dummy_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg();
return v_res_242_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___closed__0(void){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___redArg();
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM(uint8_t v_pu_244_){
_start:
{
lean_object* v___x_245_; 
v___x_245_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___closed__0, &l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___closed__0_once, _init_l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___closed__0);
return v___x_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM___boxed(lean_object* v_pu_246_){
_start:
{
uint8_t v_pu_boxed_247_; lean_object* v_res_248_; 
v_pu_boxed_247_ = lean_unbox(v_pu_246_);
v_res_248_ = l_Lean_Compiler_LCNF_Internalize_instMonadFVarSubstStateInternalizeM(v_pu_boxed_247_);
return v_res_248_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2___redArg(lean_object* v_a_249_, lean_object* v_x_250_){
_start:
{
if (!lean_is_scalar(v_x_250_))
{
lean_object* v_key_252_; lean_object* v_tail_253_; uint8_t v___x_254_; 
v_key_252_ = lean_ctor_get(v_x_250_, 0);
v_tail_253_ = lean_ctor_get(v_x_250_, 2);
v___x_254_ = l_Lean_instBEqFVarId_beq(v_key_252_, v_a_249_);
if (v___x_254_ == 0)
{
v_x_250_ = v_tail_253_;
goto _start;
}
else
{
return v___x_254_;
}
}
else
{
uint8_t v___x_251_; 
v___x_251_ = 0;
return v___x_251_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2___redArg___boxed(lean_object* v_a_256_, lean_object* v_x_257_){
_start:
{
uint8_t v_res_258_; lean_object* v_r_259_; 
v_res_258_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2___redArg(v_a_256_, v_x_257_);
lean_dec(v_x_257_);
lean_dec(v_a_256_);
v_r_259_ = lean_box(v_res_258_);
return v_r_259_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__4___redArg(lean_object* v_a_260_, lean_object* v_b_261_, lean_object* v_x_262_){
_start:
{
if (!lean_is_scalar(v_x_262_))
{
lean_object* v_key_263_; lean_object* v_value_264_; lean_object* v_tail_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_277_; 
v_key_263_ = lean_ctor_get(v_x_262_, 0);
v_value_264_ = lean_ctor_get(v_x_262_, 1);
v_tail_265_ = lean_ctor_get(v_x_262_, 2);
v_isSharedCheck_277_ = !lean_is_exclusive(v_x_262_);
if (v_isSharedCheck_277_ == 0)
{
v___x_267_ = v_x_262_;
v_isShared_268_ = v_isSharedCheck_277_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_tail_265_);
lean_inc(v_value_264_);
lean_inc(v_key_263_);
lean_dec(v_x_262_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_277_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
uint8_t v___x_269_; 
v___x_269_ = l_Lean_instBEqFVarId_beq(v_key_263_, v_a_260_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; lean_object* v___x_272_; 
v___x_270_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__4___redArg(v_a_260_, v_b_261_, v_tail_265_);
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 2, v___x_270_);
v___x_272_ = v___x_267_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v_key_263_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_value_264_);
lean_ctor_set(v_reuseFailAlloc_273_, 2, v___x_270_);
v___x_272_ = v_reuseFailAlloc_273_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
return v___x_272_;
}
}
else
{
lean_object* v___x_275_; 
lean_dec(v_value_264_);
lean_dec(v_key_263_);
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 1, v_b_261_);
lean_ctor_set(v___x_267_, 0, v_a_260_);
v___x_275_ = v___x_267_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v_a_260_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v_b_261_);
lean_ctor_set(v_reuseFailAlloc_276_, 2, v_tail_265_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
}
else
{
lean_dec(v_b_261_);
lean_dec(v_a_260_);
return v_x_262_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_278_, lean_object* v_x_279_){
_start:
{
if (!lean_is_scalar(v_x_279_))
{
lean_object* v_key_280_; lean_object* v_value_281_; lean_object* v_tail_282_; lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_305_; 
v_key_280_ = lean_ctor_get(v_x_279_, 0);
v_value_281_ = lean_ctor_get(v_x_279_, 1);
v_tail_282_ = lean_ctor_get(v_x_279_, 2);
v_isSharedCheck_305_ = !lean_is_exclusive(v_x_279_);
if (v_isSharedCheck_305_ == 0)
{
v___x_284_ = v_x_279_;
v_isShared_285_ = v_isSharedCheck_305_;
goto v_resetjp_283_;
}
else
{
lean_inc(v_tail_282_);
lean_inc(v_value_281_);
lean_inc(v_key_280_);
lean_dec(v_x_279_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_305_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
lean_object* v___x_286_; uint64_t v___x_287_; uint64_t v___x_288_; uint64_t v___x_289_; uint64_t v_fold_290_; uint64_t v___x_291_; uint64_t v___x_292_; uint64_t v___x_293_; size_t v___x_294_; size_t v___x_295_; size_t v___x_296_; size_t v___x_297_; size_t v___x_298_; lean_object* v___x_299_; lean_object* v___x_301_; 
v___x_286_ = lean_array_get_size(v_x_278_);
v___x_287_ = l_Lean_instHashableFVarId_hash(v_key_280_);
v___x_288_ = 32ULL;
v___x_289_ = lean_uint64_shift_right(v___x_287_, v___x_288_);
v_fold_290_ = lean_uint64_xor(v___x_287_, v___x_289_);
v___x_291_ = 16ULL;
v___x_292_ = lean_uint64_shift_right(v_fold_290_, v___x_291_);
v___x_293_ = lean_uint64_xor(v_fold_290_, v___x_292_);
v___x_294_ = lean_uint64_to_usize(v___x_293_);
v___x_295_ = lean_usize_of_nat(v___x_286_);
v___x_296_ = ((size_t)1ULL);
v___x_297_ = lean_usize_sub(v___x_295_, v___x_296_);
v___x_298_ = lean_usize_land(v___x_294_, v___x_297_);
v___x_299_ = lean_array_uget_borrowed(v_x_278_, v___x_298_);
lean_inc(v___x_299_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 2, v___x_299_);
v___x_301_ = v___x_284_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_key_280_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_value_281_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v___x_299_);
v___x_301_ = v_reuseFailAlloc_304_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
lean_object* v___x_302_; 
v___x_302_ = lean_array_uset(v_x_278_, v___x_298_, v___x_301_);
v_x_278_ = v___x_302_;
v_x_279_ = v_tail_282_;
goto _start;
}
}
}
else
{
return v_x_278_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4___redArg(lean_object* v_i_306_, lean_object* v_source_307_, lean_object* v_target_308_){
_start:
{
lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_309_ = lean_array_get_size(v_source_307_);
v___x_310_ = lean_nat_dec_lt(v_i_306_, v___x_309_);
if (v___x_310_ == 0)
{
lean_dec_ref(v_source_307_);
lean_dec(v_i_306_);
return v_target_308_;
}
else
{
lean_object* v_xs_311_; lean_object* v_es_312_; lean_object* v___x_313_; lean_object* v_source_314_; lean_object* v_target_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v_xs_311_ = lean_ensure_exclusive_array(v_source_307_);
v_es_312_ = lean_array_fget_borrowed(v_xs_311_, v_i_306_);
v___x_313_ = lean_box(0);
v_source_314_ = lean_array_fset_exclusive_no_dec(v_xs_311_, v_i_306_, v___x_313_);
v_target_315_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4_spec__5___redArg(v_target_308_, v_es_312_);
v___x_316_ = lean_unsigned_to_nat(1u);
v___x_317_ = lean_nat_add(v_i_306_, v___x_316_);
lean_dec(v_i_306_);
v_i_306_ = v___x_317_;
v_source_307_ = v_source_314_;
v_target_308_ = v_target_315_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3___redArg(lean_object* v_data_319_){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v_nbuckets_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_320_ = lean_array_get_size(v_data_319_);
v___x_321_ = lean_unsigned_to_nat(2u);
v_nbuckets_322_ = lean_nat_mul(v___x_320_, v___x_321_);
v___x_323_ = lean_unsigned_to_nat(0u);
v___x_324_ = lean_box(0);
v___x_325_ = lean_mk_array(v_nbuckets_322_, v___x_324_);
v___x_326_ = lean_array_propagate_mark(v_data_319_, v___x_325_);
v___x_327_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4___redArg(v___x_323_, v_data_319_, v___x_326_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1___redArg(lean_object* v_m_328_, lean_object* v_a_329_, lean_object* v_b_330_){
_start:
{
lean_object* v_size_331_; lean_object* v_buckets_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_375_; 
v_size_331_ = lean_ctor_get(v_m_328_, 0);
v_buckets_332_ = lean_ctor_get(v_m_328_, 1);
v_isSharedCheck_375_ = !lean_is_exclusive(v_m_328_);
if (v_isSharedCheck_375_ == 0)
{
v___x_334_ = v_m_328_;
v_isShared_335_ = v_isSharedCheck_375_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_buckets_332_);
lean_inc(v_size_331_);
lean_dec(v_m_328_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_375_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_336_; uint64_t v___x_337_; uint64_t v___x_338_; uint64_t v___x_339_; uint64_t v_fold_340_; uint64_t v___x_341_; uint64_t v___x_342_; uint64_t v___x_343_; size_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; size_t v___x_348_; lean_object* v_bkt_349_; uint8_t v___x_350_; 
v___x_336_ = lean_array_get_size(v_buckets_332_);
v___x_337_ = l_Lean_instHashableFVarId_hash(v_a_329_);
v___x_338_ = 32ULL;
v___x_339_ = lean_uint64_shift_right(v___x_337_, v___x_338_);
v_fold_340_ = lean_uint64_xor(v___x_337_, v___x_339_);
v___x_341_ = 16ULL;
v___x_342_ = lean_uint64_shift_right(v_fold_340_, v___x_341_);
v___x_343_ = lean_uint64_xor(v_fold_340_, v___x_342_);
v___x_344_ = lean_uint64_to_usize(v___x_343_);
v___x_345_ = lean_usize_of_nat(v___x_336_);
v___x_346_ = ((size_t)1ULL);
v___x_347_ = lean_usize_sub(v___x_345_, v___x_346_);
v___x_348_ = lean_usize_land(v___x_344_, v___x_347_);
v_bkt_349_ = lean_array_uget_borrowed(v_buckets_332_, v___x_348_);
v___x_350_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2___redArg(v_a_329_, v_bkt_349_);
if (v___x_350_ == 0)
{
lean_object* v___x_351_; lean_object* v_size_x27_352_; lean_object* v___x_353_; lean_object* v_buckets_x27_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_351_ = lean_unsigned_to_nat(1u);
v_size_x27_352_ = lean_nat_add(v_size_331_, v___x_351_);
lean_dec(v_size_331_);
lean_inc(v_bkt_349_);
v___x_353_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_353_, 0, v_a_329_);
lean_ctor_set(v___x_353_, 1, v_b_330_);
lean_ctor_set(v___x_353_, 2, v_bkt_349_);
v_buckets_x27_354_ = lean_array_uset(v_buckets_332_, v___x_348_, v___x_353_);
v___x_355_ = lean_unsigned_to_nat(4u);
v___x_356_ = lean_nat_mul(v_size_x27_352_, v___x_355_);
v___x_357_ = lean_unsigned_to_nat(3u);
v___x_358_ = lean_nat_div(v___x_356_, v___x_357_);
lean_dec(v___x_356_);
v___x_359_ = lean_array_get_size(v_buckets_x27_354_);
v___x_360_ = lean_nat_dec_le(v___x_358_, v___x_359_);
lean_dec(v___x_358_);
if (v___x_360_ == 0)
{
lean_object* v_val_361_; lean_object* v___x_363_; 
v_val_361_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3___redArg(v_buckets_x27_354_);
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 1, v_val_361_);
lean_ctor_set(v___x_334_, 0, v_size_x27_352_);
v___x_363_ = v___x_334_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v_size_x27_352_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v_val_361_);
v___x_363_ = v_reuseFailAlloc_364_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
return v___x_363_;
}
}
else
{
lean_object* v___x_366_; 
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 1, v_buckets_x27_354_);
lean_ctor_set(v___x_334_, 0, v_size_x27_352_);
v___x_366_ = v___x_334_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_size_x27_352_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_buckets_x27_354_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
}
else
{
lean_object* v___x_368_; lean_object* v_buckets_x27_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_373_; 
lean_inc(v_bkt_349_);
v___x_368_ = lean_box(0);
v_buckets_x27_369_ = lean_array_uset(v_buckets_332_, v___x_348_, v___x_368_);
v___x_370_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__4___redArg(v_a_329_, v_b_330_, v_bkt_349_);
v___x_371_ = lean_array_uset(v_buckets_x27_369_, v___x_348_, v___x_370_);
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 1, v___x_371_);
v___x_373_ = v___x_334_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_size_331_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v___x_371_);
v___x_373_ = v_reuseFailAlloc_374_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
return v___x_373_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0___redArg(lean_object* v___y_376_){
_start:
{
lean_object* v___x_378_; lean_object* v_ngen_379_; lean_object* v_namePrefix_380_; lean_object* v_idx_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_411_; 
v___x_378_ = lean_st_ref_get(v___y_376_);
v_ngen_379_ = lean_ctor_get(v___x_378_, 2);
lean_inc_ref(v_ngen_379_);
lean_dec(v___x_378_);
v_namePrefix_380_ = lean_ctor_get(v_ngen_379_, 0);
v_idx_381_ = lean_ctor_get(v_ngen_379_, 1);
v_isSharedCheck_411_ = !lean_is_exclusive(v_ngen_379_);
if (v_isSharedCheck_411_ == 0)
{
v___x_383_ = v_ngen_379_;
v_isShared_384_ = v_isSharedCheck_411_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_idx_381_);
lean_inc(v_namePrefix_380_);
lean_dec(v_ngen_379_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_411_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v_r_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_389_; 
lean_inc(v_idx_381_);
lean_inc(v_namePrefix_380_);
v_r_385_ = l_Lean_Name_num___override(v_namePrefix_380_, v_idx_381_);
v___x_386_ = lean_unsigned_to_nat(1u);
v___x_387_ = lean_nat_add(v_idx_381_, v___x_386_);
lean_dec(v_idx_381_);
if (v_isShared_384_ == 0)
{
lean_ctor_set(v___x_383_, 1, v___x_387_);
v___x_389_ = v___x_383_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v_namePrefix_380_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v___x_387_);
v___x_389_ = v_reuseFailAlloc_410_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
lean_object* v___x_390_; lean_object* v_env_391_; lean_object* v_nextMacroScope_392_; lean_object* v_auxDeclNGen_393_; lean_object* v_traceState_394_; lean_object* v_cache_395_; lean_object* v_recordedDeps_396_; lean_object* v_messages_397_; lean_object* v_infoState_398_; lean_object* v_snapshotTasks_399_; lean_object* v___x_401_; uint8_t v_isShared_402_; uint8_t v_isSharedCheck_408_; 
v___x_390_ = lean_st_ref_take(v___y_376_);
v_env_391_ = lean_ctor_get(v___x_390_, 0);
v_nextMacroScope_392_ = lean_ctor_get(v___x_390_, 1);
v_auxDeclNGen_393_ = lean_ctor_get(v___x_390_, 3);
v_traceState_394_ = lean_ctor_get(v___x_390_, 4);
v_cache_395_ = lean_ctor_get(v___x_390_, 5);
v_recordedDeps_396_ = lean_ctor_get(v___x_390_, 6);
v_messages_397_ = lean_ctor_get(v___x_390_, 7);
v_infoState_398_ = lean_ctor_get(v___x_390_, 8);
v_snapshotTasks_399_ = lean_ctor_get(v___x_390_, 9);
v_isSharedCheck_408_ = !lean_is_exclusive(v___x_390_);
if (v_isSharedCheck_408_ == 0)
{
lean_object* v_unused_409_; 
v_unused_409_ = lean_ctor_get(v___x_390_, 2);
lean_dec(v_unused_409_);
v___x_401_ = v___x_390_;
v_isShared_402_ = v_isSharedCheck_408_;
goto v_resetjp_400_;
}
else
{
lean_inc(v_snapshotTasks_399_);
lean_inc(v_infoState_398_);
lean_inc(v_messages_397_);
lean_inc(v_recordedDeps_396_);
lean_inc(v_cache_395_);
lean_inc(v_traceState_394_);
lean_inc(v_auxDeclNGen_393_);
lean_inc(v_nextMacroScope_392_);
lean_inc(v_env_391_);
lean_dec(v___x_390_);
v___x_401_ = lean_box(0);
v_isShared_402_ = v_isSharedCheck_408_;
goto v_resetjp_400_;
}
v_resetjp_400_:
{
lean_object* v___x_404_; 
if (v_isShared_402_ == 0)
{
lean_ctor_set(v___x_401_, 2, v___x_389_);
v___x_404_ = v___x_401_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_env_391_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v_nextMacroScope_392_);
lean_ctor_set(v_reuseFailAlloc_407_, 2, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_407_, 3, v_auxDeclNGen_393_);
lean_ctor_set(v_reuseFailAlloc_407_, 4, v_traceState_394_);
lean_ctor_set(v_reuseFailAlloc_407_, 5, v_cache_395_);
lean_ctor_set(v_reuseFailAlloc_407_, 6, v_recordedDeps_396_);
lean_ctor_set(v_reuseFailAlloc_407_, 7, v_messages_397_);
lean_ctor_set(v_reuseFailAlloc_407_, 8, v_infoState_398_);
lean_ctor_set(v_reuseFailAlloc_407_, 9, v_snapshotTasks_399_);
v___x_404_ = v_reuseFailAlloc_407_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
lean_object* v___x_405_; uint8_t v_tag_406_; 
v___x_405_ = lean_st_ref_put(v___y_376_, v___x_404_);
v_tag_406_ = 0;
struct lean_results_1 _res = {v_r_385_, v_tag_406_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0___redArg___boxed(lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
lean_object* v_res_414_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0___redArg(v___y_412_);
v_res_414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_414_, 0, _res.v0);
}
lean_dec(v___y_412_);
return v_res_414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0(uint8_t v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_){
_start:
{
lean_object* v___y_422_; uint8_t v___y_423_; uint8_t v_tag_424_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0___redArg(v___y_420_);
v___y_422_ = _res.v0;
v___y_423_ = _res.v1;
}
v_tag_424_ = 0;
struct lean_results_1 _res = {v___y_422_, v_tag_424_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0___boxed(lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
uint8_t v___y_2621__boxed_432_; lean_object* v_res_433_; 
v___y_2621__boxed_432_ = lean_unbox(v___y_425_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0(v___y_2621__boxed_432_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v_res_433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_433_, 0, _res.v0);
}
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec(v___y_428_);
lean_dec_ref(v___y_427_);
lean_dec(v___y_426_);
return v_res_433_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___redArg(lean_object* v_fvarId_434_, uint8_t v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_){
_start:
{
lean_object* v___y_442_; uint8_t v___y_443_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0(v_a_435_, v_a_436_, v_a_437_, v_a_438_, v_a_439_, v_a_440_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; uint8_t v_tag_448_; 
v___x_444_ = lean_st_ref_take(v_a_436_);
lean_inc(v___y_442_);
v___x_445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_445_, 0, v___y_442_);
v___x_446_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1___redArg(v___x_444_, v_fvarId_434_, v___x_445_);
v___x_447_ = lean_st_ref_put(v_a_436_, v___x_446_);
v_tag_448_ = 0;
struct lean_results_1 _res = {v___y_442_, v_tag_448_};
return _res;
}
else
{
lean_dec(v_fvarId_434_);
struct lean_results_1 _res = {v___y_442_, v___y_443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___redArg___boxed(lean_object* v_fvarId_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_){
_start:
{
uint8_t v_a_boxed_457_; lean_object* v_res_458_; 
v_a_boxed_457_ = lean_unbox(v_a_450_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___redArg(v_fvarId_449_, v_a_boxed_457_, v_a_451_, v_a_452_, v_a_453_, v_a_454_, v_a_455_);
v_res_458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_458_, 0, _res.v0);
}
lean_dec(v_a_455_);
lean_dec_ref(v_a_454_);
lean_dec(v_a_453_);
lean_dec_ref(v_a_452_);
lean_dec(v_a_451_);
return v_res_458_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId(uint8_t v_pu_459_, lean_object* v_fvarId_460_, uint8_t v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
return l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___redArg(v_fvarId_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___boxed(lean_object* v_pu_470_, lean_object* v_fvarId_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_){
_start:
{
uint8_t v_pu_boxed_479_; uint8_t v_a_boxed_480_; lean_object* v_res_481_; 
v_pu_boxed_479_ = lean_unbox(v_pu_470_);
v_a_boxed_480_ = lean_unbox(v_a_472_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId(v_pu_boxed_479_, v_fvarId_471_, v_a_boxed_480_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_);
v_res_481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_481_, 0, _res.v0);
}
lean_dec(v_a_477_);
lean_dec_ref(v_a_476_);
lean_dec(v_a_475_);
lean_dec_ref(v_a_474_);
lean_dec(v_a_473_);
return v_res_481_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0(uint8_t v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0___redArg(v___y_487_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0___boxed(lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_){
_start:
{
uint8_t v___y_2679__boxed_498_; lean_object* v_res_499_; 
v___y_2679__boxed_498_ = lean_unbox(v___y_491_);
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__0_spec__0(v___y_2679__boxed_498_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_);
v_res_499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_499_, 0, _res.v0);
}
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
lean_dec(v___y_492_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1(lean_object* v_00_u03b2_500_, lean_object* v_m_501_, lean_object* v_a_502_, lean_object* v_b_503_){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1___redArg(v_m_501_, v_a_502_, v_b_503_);
return v___x_504_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2(lean_object* v_00_u03b2_505_, lean_object* v_a_506_, lean_object* v_x_507_){
_start:
{
uint8_t v___x_508_; 
v___x_508_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2___redArg(v_a_506_, v_x_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2___boxed(lean_object* v_00_u03b2_509_, lean_object* v_a_510_, lean_object* v_x_511_){
_start:
{
uint8_t v_res_512_; lean_object* v_r_513_; 
v_res_512_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__2(v_00_u03b2_509_, v_a_510_, v_x_511_);
lean_dec(v_x_511_);
lean_dec(v_a_510_);
v_r_513_ = lean_box(v_res_512_);
return v_r_513_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3(lean_object* v_00_u03b2_514_, lean_object* v_data_515_){
_start:
{
lean_object* v___x_516_; 
v___x_516_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3___redArg(v_data_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__4(lean_object* v_00_u03b2_517_, lean_object* v_a_518_, lean_object* v_b_519_, lean_object* v_x_520_){
_start:
{
lean_object* v___x_521_; 
v___x_521_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__4___redArg(v_a_518_, v_b_519_, v_x_520_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_522_, lean_object* v_i_523_, lean_object* v_source_524_, lean_object* v_target_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4___redArg(v_i_523_, v_source_524_, v_target_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_527_, lean_object* v_x_528_, lean_object* v_x_529_){
_start:
{
lean_object* v___x_530_; 
v___x_530_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId_spec__1_spec__3_spec__4_spec__5___redArg(v_x_528_, v_x_529_);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1___redArg(lean_object* v_a_531_, lean_object* v_x_532_){
_start:
{
if (!lean_is_scalar(v_x_532_))
{
lean_object* v_key_534_; lean_object* v_value_535_; lean_object* v_tail_536_; uint8_t v___x_537_; 
v_key_534_ = lean_ctor_get(v_x_532_, 0);
v_value_535_ = lean_ctor_get(v_x_532_, 1);
v_tail_536_ = lean_ctor_get(v_x_532_, 2);
v___x_537_ = l_Lean_instBEqFVarId_beq(v_key_534_, v_a_531_);
if (v___x_537_ == 0)
{
v_x_532_ = v_tail_536_;
goto _start;
}
else
{
lean_object* v___x_539_; 
lean_inc(v_value_535_);
v___x_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_539_, 0, v_value_535_);
return v___x_539_;
}
}
else
{
lean_object* v___x_533_; 
v___x_533_ = lean_box(0);
return v___x_533_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_540_, lean_object* v_x_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1___redArg(v_a_540_, v_x_541_);
lean_dec(v_x_541_);
lean_dec(v_a_540_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___redArg(lean_object* v_m_543_, lean_object* v_a_544_){
_start:
{
lean_object* v_buckets_545_; lean_object* v___x_546_; uint64_t v___x_547_; uint64_t v___x_548_; uint64_t v___x_549_; uint64_t v_fold_550_; uint64_t v___x_551_; uint64_t v___x_552_; uint64_t v___x_553_; size_t v___x_554_; size_t v___x_555_; size_t v___x_556_; size_t v___x_557_; size_t v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v_buckets_545_ = lean_ctor_get(v_m_543_, 1);
v___x_546_ = lean_array_get_size(v_buckets_545_);
v___x_547_ = l_Lean_instHashableFVarId_hash(v_a_544_);
v___x_548_ = 32ULL;
v___x_549_ = lean_uint64_shift_right(v___x_547_, v___x_548_);
v_fold_550_ = lean_uint64_xor(v___x_547_, v___x_549_);
v___x_551_ = 16ULL;
v___x_552_ = lean_uint64_shift_right(v_fold_550_, v___x_551_);
v___x_553_ = lean_uint64_xor(v_fold_550_, v___x_552_);
v___x_554_ = lean_uint64_to_usize(v___x_553_);
v___x_555_ = lean_usize_of_nat(v___x_546_);
v___x_556_ = ((size_t)1ULL);
v___x_557_ = lean_usize_sub(v___x_555_, v___x_556_);
v___x_558_ = lean_usize_land(v___x_554_, v___x_557_);
v___x_559_ = lean_array_uget_borrowed(v_buckets_545_, v___x_558_);
v___x_560_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1___redArg(v_a_544_, v___x_559_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___redArg___boxed(lean_object* v_m_561_, lean_object* v_a_562_){
_start:
{
lean_object* v_res_563_; 
v_res_563_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___redArg(v_m_561_, v_a_562_);
lean_dec(v_a_562_);
lean_dec_ref(v_m_561_);
return v_res_563_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__0(void){
_start:
{
lean_object* v___x_564_; 
v___x_564_ = l_instMonadEIO___redArg();
return v___x_564_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2(lean_object* v_msg_569_, uint8_t v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v_toApplicative_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_643_; 
v___x_577_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__0);
v___x_578_ = l_StateRefT_x27_instMonad___redArg(v___x_577_);
v_toApplicative_579_ = lean_ctor_get(v___x_578_, 0);
v_isSharedCheck_643_ = !lean_is_exclusive(v___x_578_);
if (v_isSharedCheck_643_ == 0)
{
lean_object* v_unused_644_; 
v_unused_644_ = lean_ctor_get(v___x_578_, 1);
lean_dec(v_unused_644_);
v___x_581_ = v___x_578_;
v_isShared_582_ = v_isSharedCheck_643_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_toApplicative_579_);
lean_dec(v___x_578_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_643_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v_toFunctor_583_; lean_object* v_toSeq_584_; lean_object* v_toSeqLeft_585_; lean_object* v_toSeqRight_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_641_; 
v_toFunctor_583_ = lean_ctor_get(v_toApplicative_579_, 0);
v_toSeq_584_ = lean_ctor_get(v_toApplicative_579_, 2);
v_toSeqLeft_585_ = lean_ctor_get(v_toApplicative_579_, 3);
v_toSeqRight_586_ = lean_ctor_get(v_toApplicative_579_, 4);
v_isSharedCheck_641_ = !lean_is_exclusive(v_toApplicative_579_);
if (v_isSharedCheck_641_ == 0)
{
lean_object* v_unused_642_; 
v_unused_642_ = lean_ctor_get(v_toApplicative_579_, 1);
lean_dec(v_unused_642_);
v___x_588_ = v_toApplicative_579_;
v_isShared_589_ = v_isSharedCheck_641_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_toSeqRight_586_);
lean_inc(v_toSeqLeft_585_);
lean_inc(v_toSeq_584_);
lean_inc(v_toFunctor_583_);
lean_dec(v_toApplicative_579_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_641_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___f_590_; lean_object* v___f_591_; lean_object* v___f_592_; lean_object* v___f_593_; lean_object* v___x_594_; lean_object* v___f_595_; lean_object* v___f_596_; lean_object* v___f_597_; lean_object* v___x_599_; 
v___f_590_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__1));
v___f_591_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__2));
lean_inc_ref(v_toFunctor_583_);
v___f_592_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_592_, 0, v_toFunctor_583_);
v___f_593_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_593_, 0, v_toFunctor_583_);
v___x_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_594_, 0, v___f_592_);
lean_ctor_set(v___x_594_, 1, v___f_593_);
v___f_595_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_595_, 0, v_toSeqRight_586_);
v___f_596_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_596_, 0, v_toSeqLeft_585_);
v___f_597_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_597_, 0, v_toSeq_584_);
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 4, v___f_595_);
lean_ctor_set(v___x_588_, 3, v___f_596_);
lean_ctor_set(v___x_588_, 2, v___f_597_);
lean_ctor_set(v___x_588_, 1, v___f_590_);
lean_ctor_set(v___x_588_, 0, v___x_594_);
v___x_599_ = v___x_588_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_594_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v___f_590_);
lean_ctor_set(v_reuseFailAlloc_640_, 2, v___f_597_);
lean_ctor_set(v_reuseFailAlloc_640_, 3, v___f_596_);
lean_ctor_set(v_reuseFailAlloc_640_, 4, v___f_595_);
v___x_599_ = v_reuseFailAlloc_640_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
lean_object* v___x_601_; 
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 1, v___f_591_);
lean_ctor_set(v___x_581_, 0, v___x_599_);
v___x_601_ = v___x_581_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v___x_599_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v___f_591_);
v___x_601_ = v_reuseFailAlloc_639_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
lean_object* v___x_602_; lean_object* v_toApplicative_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_637_; 
v___x_602_ = l_StateRefT_x27_instMonad___redArg(v___x_601_);
v_toApplicative_603_ = lean_ctor_get(v___x_602_, 0);
v_isSharedCheck_637_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_637_ == 0)
{
lean_object* v_unused_638_; 
v_unused_638_ = lean_ctor_get(v___x_602_, 1);
lean_dec(v_unused_638_);
v___x_605_ = v___x_602_;
v_isShared_606_ = v_isSharedCheck_637_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_toApplicative_603_);
lean_dec(v___x_602_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_637_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
lean_object* v_toFunctor_607_; lean_object* v_toSeq_608_; lean_object* v_toSeqLeft_609_; lean_object* v_toSeqRight_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_635_; 
v_toFunctor_607_ = lean_ctor_get(v_toApplicative_603_, 0);
v_toSeq_608_ = lean_ctor_get(v_toApplicative_603_, 2);
v_toSeqLeft_609_ = lean_ctor_get(v_toApplicative_603_, 3);
v_toSeqRight_610_ = lean_ctor_get(v_toApplicative_603_, 4);
v_isSharedCheck_635_ = !lean_is_exclusive(v_toApplicative_603_);
if (v_isSharedCheck_635_ == 0)
{
lean_object* v_unused_636_; 
v_unused_636_ = lean_ctor_get(v_toApplicative_603_, 1);
lean_dec(v_unused_636_);
v___x_612_ = v_toApplicative_603_;
v_isShared_613_ = v_isSharedCheck_635_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_toSeqRight_610_);
lean_inc(v_toSeqLeft_609_);
lean_inc(v_toSeq_608_);
lean_inc(v_toFunctor_607_);
lean_dec(v_toApplicative_603_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_635_;
goto v_resetjp_611_;
}
v_resetjp_611_:
{
lean_object* v___f_614_; lean_object* v___f_615_; lean_object* v___f_616_; lean_object* v___f_617_; lean_object* v___x_618_; lean_object* v___f_619_; lean_object* v___f_620_; lean_object* v___f_621_; lean_object* v___x_623_; 
v___f_614_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__3));
v___f_615_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__4));
lean_inc_ref(v_toFunctor_607_);
v___f_616_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_616_, 0, v_toFunctor_607_);
v___f_617_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_617_, 0, v_toFunctor_607_);
v___x_618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_618_, 0, v___f_616_);
lean_ctor_set(v___x_618_, 1, v___f_617_);
v___f_619_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_619_, 0, v_toSeqRight_610_);
v___f_620_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_620_, 0, v_toSeqLeft_609_);
v___f_621_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_621_, 0, v_toSeq_608_);
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 4, v___f_619_);
lean_ctor_set(v___x_612_, 3, v___f_620_);
lean_ctor_set(v___x_612_, 2, v___f_621_);
lean_ctor_set(v___x_612_, 1, v___f_614_);
lean_ctor_set(v___x_612_, 0, v___x_618_);
v___x_623_ = v___x_612_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___x_618_);
lean_ctor_set(v_reuseFailAlloc_634_, 1, v___f_614_);
lean_ctor_set(v_reuseFailAlloc_634_, 2, v___f_621_);
lean_ctor_set(v_reuseFailAlloc_634_, 3, v___f_620_);
lean_ctor_set(v_reuseFailAlloc_634_, 4, v___f_619_);
v___x_623_ = v_reuseFailAlloc_634_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
lean_object* v___x_625_; 
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 1, v___f_615_);
lean_ctor_set(v___x_605_, 0, v___x_623_);
v___x_625_ = v___x_605_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___x_623_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v___f_615_);
v___x_625_ = v_reuseFailAlloc_633_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___f_629_; lean_object* v___x_5377__overap_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_626_ = l_StateRefT_x27_instMonad___redArg(v___x_625_);
v___x_627_ = l_Lean_instInhabitedExpr;
v___x_628_ = l_instInhabitedOfMonad___redArg(v___x_626_, v___x_627_);
v___f_629_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_629_, 0, v___x_628_);
v___x_5377__overap_630_ = lean_panic_fn_borrowed(v___f_629_, v_msg_569_);
lean_dec_ref(v___f_629_);
v___x_631_ = lean_box(v___y_570_);
lean_inc(v___y_575_);
lean_inc_ref(v___y_574_);
lean_inc(v___y_573_);
lean_inc_ref(v___y_572_);
lean_inc(v___y_571_);
v___x_632_ = lean_apply_7(v___x_5377__overap_630_, v___x_631_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_632_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_632_);
lean_dec_ref(v___x_632_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___boxed(lean_object* v_msg_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
uint8_t v___y_5526__boxed_653_; lean_object* v_res_654_; 
v___y_5526__boxed_653_ = lean_unbox(v___y_646_);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2(v_msg_645_, v___y_5526__boxed_653_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_);
v_res_654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_654_, 0, _res.v0);
}
lean_dec(v___y_651_);
lean_dec_ref(v___y_650_);
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
lean_dec(v___y_647_);
return v_res_654_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__3(void){
_start:
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_658_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_659_ = lean_unsigned_to_nat(20u);
v___x_660_ = lean_unsigned_to_nat(88u);
v___x_661_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__1));
v___x_662_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_663_ = l_mkPanicMessageWithDecl(v___x_662_, v___x_661_, v___x_660_, v___x_659_, v___x_658_);
return v___x_663_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(uint8_t v_pu_664_, lean_object* v_e_665_, uint8_t v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_){
_start:
{
uint8_t v___x_673_; 
v___x_673_ = l_Lean_Expr_hasFVar(v_e_665_);
if (v___x_673_ == 0)
{
uint8_t v_tag_674_; 
v_tag_674_ = 0;
struct lean_results_1 _res = {v_e_665_, v_tag_674_};
return _res;
}
else
{
switch(lean_ptr_tag(v_e_665_))
{
case 1:
{
lean_object* v_fvarId_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v_fvarId_675_ = lean_ctor_get(v_e_665_, 0);
v___x_676_ = lean_st_ref_get(v_a_667_);
v___x_677_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___redArg(v___x_676_, v_fvarId_675_);
lean_dec(v___x_676_);
if (!lean_is_scalar(v___x_677_))
{
lean_object* v_val_679_; 
lean_dec_ref_known(v_e_665_, 1);
v_val_679_ = lean_ctor_get(v___x_677_, 0);
lean_inc(v_val_679_);
lean_dec_ref_known(v___x_677_, 1);
switch(lean_obj_tag(v_val_679_))
{
case 0:
{
lean_object* v___x_680_; uint8_t v_tag_681_; 
v___x_680_ = l_Lean_Compiler_LCNF_erasedExpr;
v_tag_681_ = 0;
struct lean_results_1 _res = {v___x_680_, v_tag_681_};
return _res;
}
case 1:
{
lean_object* v_fvarId_682_; lean_object* v___y_683_; uint8_t v___y_684_; 
v_fvarId_682_ = lean_ctor_get(v_val_679_, 0);
lean_inc(v_fvarId_682_);
lean_dec_ref_known(v_val_679_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_664_, v_fvarId_682_, v_a_669_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
if (v___y_684_ == 0)
{
if (!lean_is_scalar(v___y_683_))
{
lean_object* v___x_687_; uint8_t v_tag_688_; 
lean_dec_ref_known(v___y_683_, 1);
v___x_687_ = l_Lean_Expr_fvar___override(v_fvarId_682_);
v_tag_688_ = 0;
struct lean_results_1 _res = {v___x_687_, v_tag_688_};
return _res;
}
else
{
lean_object* v___x_685_; uint8_t v_tag_686_; 
lean_dec(v_fvarId_682_);
v___x_685_ = l_Lean_Compiler_LCNF_anyExpr;
v_tag_686_ = 0;
struct lean_results_1 _res = {v___x_685_, v_tag_686_};
return _res;
}
}
else
{
uint8_t v_tag_689_; 
lean_dec(v_fvarId_682_);
v_tag_689_ = 1;
struct lean_results_1 _res = {v___y_683_, v_tag_689_};
return _res;
}
}
case 2:
{
lean_object* v_expr_690_; uint8_t v_tag_691_; 
v_expr_690_ = lean_ctor_get(v_val_679_, 0);
lean_inc_ref(v_expr_690_);
lean_dec_ref_known(v_val_679_, 1);
v_tag_691_ = 0;
struct lean_results_1 _res = {v_expr_690_, v_tag_691_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_678_; 
v_tag_678_ = 0;
struct lean_results_1 _res = {v_e_665_, v_tag_678_};
return _res;
}
}
case 5:
{
lean_object* v_fn_692_; lean_object* v_arg_693_; lean_object* v___y_694_; uint8_t v___y_695_; 
v_fn_692_ = lean_ctor_get(v_e_665_, 0);
v_arg_693_ = lean_ctor_get(v_e_665_, 1);
lean_inc_ref(v_fn_692_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_goApp(v_pu_664_, v_fn_692_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v___y_694_ = _res.v0;
v___y_695_ = _res.v1;
}
if (v___y_695_ == 0)
{
lean_object* v___y_696_; uint8_t v___y_697_; 
lean_inc_ref(v_arg_693_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_664_, v_arg_693_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v___y_696_ = _res.v0;
v___y_697_ = _res.v1;
}
if (v___y_697_ == 0)
{
lean_object* v___y_699_; size_t v___x_702_; size_t v___x_703_; uint8_t v___x_704_; 
v___x_702_ = lean_ptr_addr(v_fn_692_);
v___x_703_ = lean_ptr_addr(v___y_694_);
v___x_704_ = lean_usize_dec_eq(v___x_702_, v___x_703_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; 
lean_dec_ref_known(v_e_665_, 2);
v___x_705_ = l_Lean_Expr_app___override(v___y_694_, v___y_696_);
v___y_699_ = v___x_705_;
goto v___jp_698_;
}
else
{
size_t v___x_706_; size_t v___x_707_; uint8_t v___x_708_; 
v___x_706_ = lean_ptr_addr(v_arg_693_);
v___x_707_ = lean_ptr_addr(v___y_696_);
v___x_708_ = lean_usize_dec_eq(v___x_706_, v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; 
lean_dec_ref_known(v_e_665_, 2);
v___x_709_ = l_Lean_Expr_app___override(v___y_694_, v___y_696_);
v___y_699_ = v___x_709_;
goto v___jp_698_;
}
else
{
lean_dec(v___y_696_);
lean_dec(v___y_694_);
v___y_699_ = v_e_665_;
goto v___jp_698_;
}
}
v___jp_698_:
{
lean_object* v___x_700_; uint8_t v_tag_701_; 
v___x_700_ = l_Lean_Expr_headBeta(v___y_699_);
lean_dec_ref(v___y_699_);
v_tag_701_ = 0;
struct lean_results_1 _res = {v___x_700_, v_tag_701_};
return _res;
}
}
else
{
lean_dec(v___y_694_);
lean_dec_ref_known(v_e_665_, 2);
struct lean_results_1 _res = {v___y_696_, v___y_697_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_665_, 2);
struct lean_results_1 _res = {v___y_694_, v___y_695_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_710_; lean_object* v_binderType_711_; lean_object* v_body_712_; uint8_t v_binderInfo_713_; lean_object* v___y_714_; uint8_t v___y_715_; 
v_binderName_710_ = lean_ctor_get(v_e_665_, 0);
v_binderType_711_ = lean_ctor_get(v_e_665_, 1);
v_body_712_ = lean_ctor_get(v_e_665_, 2);
v_binderInfo_713_ = lean_ctor_get_uint8(v_e_665_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_711_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_664_, v_binderType_711_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v___y_714_ = _res.v0;
v___y_715_ = _res.v1;
}
if (v___y_715_ == 0)
{
lean_object* v___y_716_; uint8_t v___y_717_; 
lean_inc_ref(v_body_712_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_664_, v_body_712_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v___y_716_ = _res.v0;
v___y_717_ = _res.v1;
}
if (v___y_717_ == 0)
{
size_t v___x_718_; size_t v___x_719_; uint8_t v___x_720_; 
v___x_718_ = lean_ptr_addr(v_binderType_711_);
v___x_719_ = lean_ptr_addr(v___y_714_);
v___x_720_ = lean_usize_dec_eq(v___x_718_, v___x_719_);
if (v___x_720_ == 0)
{
lean_object* v___x_721_; uint8_t v_tag_722_; 
lean_inc(v_binderName_710_);
lean_dec_ref_known(v_e_665_, 3);
v___x_721_ = l_Lean_Expr_lam___override(v_binderName_710_, v___y_714_, v___y_716_, v_binderInfo_713_);
v_tag_722_ = 0;
struct lean_results_1 _res = {v___x_721_, v_tag_722_};
return _res;
}
else
{
size_t v___x_723_; size_t v___x_724_; uint8_t v___x_725_; 
v___x_723_ = lean_ptr_addr(v_body_712_);
v___x_724_ = lean_ptr_addr(v___y_716_);
v___x_725_ = lean_usize_dec_eq(v___x_723_, v___x_724_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; uint8_t v_tag_727_; 
lean_inc(v_binderName_710_);
lean_dec_ref_known(v_e_665_, 3);
v___x_726_ = l_Lean_Expr_lam___override(v_binderName_710_, v___y_714_, v___y_716_, v_binderInfo_713_);
v_tag_727_ = 0;
struct lean_results_1 _res = {v___x_726_, v_tag_727_};
return _res;
}
else
{
uint8_t v___x_728_; 
v___x_728_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_713_, v_binderInfo_713_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; uint8_t v_tag_730_; 
lean_inc(v_binderName_710_);
lean_dec_ref_known(v_e_665_, 3);
v___x_729_ = l_Lean_Expr_lam___override(v_binderName_710_, v___y_714_, v___y_716_, v_binderInfo_713_);
v_tag_730_ = 0;
struct lean_results_1 _res = {v___x_729_, v_tag_730_};
return _res;
}
else
{
uint8_t v_tag_731_; 
lean_dec(v___y_716_);
lean_dec(v___y_714_);
v_tag_731_ = 0;
struct lean_results_1 _res = {v_e_665_, v_tag_731_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_714_);
lean_dec_ref_known(v_e_665_, 3);
struct lean_results_1 _res = {v___y_716_, v___y_717_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_665_, 3);
struct lean_results_1 _res = {v___y_714_, v___y_715_};
return _res;
}
}
case 7:
{
lean_object* v_binderName_732_; lean_object* v_binderType_733_; lean_object* v_body_734_; uint8_t v_binderInfo_735_; lean_object* v___y_736_; uint8_t v___y_737_; 
v_binderName_732_ = lean_ctor_get(v_e_665_, 0);
v_binderType_733_ = lean_ctor_get(v_e_665_, 1);
v_body_734_ = lean_ctor_get(v_e_665_, 2);
v_binderInfo_735_ = lean_ctor_get_uint8(v_e_665_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_733_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_664_, v_binderType_733_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
if (v___y_737_ == 0)
{
lean_object* v___y_738_; uint8_t v___y_739_; 
lean_inc_ref(v_body_734_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_664_, v_body_734_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v___y_738_ = _res.v0;
v___y_739_ = _res.v1;
}
if (v___y_739_ == 0)
{
size_t v___x_740_; size_t v___x_741_; uint8_t v___x_742_; 
v___x_740_ = lean_ptr_addr(v_binderType_733_);
v___x_741_ = lean_ptr_addr(v___y_736_);
v___x_742_ = lean_usize_dec_eq(v___x_740_, v___x_741_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; uint8_t v_tag_744_; 
lean_inc(v_binderName_732_);
lean_dec_ref_known(v_e_665_, 3);
v___x_743_ = l_Lean_Expr_forallE___override(v_binderName_732_, v___y_736_, v___y_738_, v_binderInfo_735_);
v_tag_744_ = 0;
struct lean_results_1 _res = {v___x_743_, v_tag_744_};
return _res;
}
else
{
size_t v___x_745_; size_t v___x_746_; uint8_t v___x_747_; 
v___x_745_ = lean_ptr_addr(v_body_734_);
v___x_746_ = lean_ptr_addr(v___y_738_);
v___x_747_ = lean_usize_dec_eq(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; uint8_t v_tag_749_; 
lean_inc(v_binderName_732_);
lean_dec_ref_known(v_e_665_, 3);
v___x_748_ = l_Lean_Expr_forallE___override(v_binderName_732_, v___y_736_, v___y_738_, v_binderInfo_735_);
v_tag_749_ = 0;
struct lean_results_1 _res = {v___x_748_, v_tag_749_};
return _res;
}
else
{
uint8_t v___x_750_; 
v___x_750_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_735_, v_binderInfo_735_);
if (v___x_750_ == 0)
{
lean_object* v___x_751_; uint8_t v_tag_752_; 
lean_inc(v_binderName_732_);
lean_dec_ref_known(v_e_665_, 3);
v___x_751_ = l_Lean_Expr_forallE___override(v_binderName_732_, v___y_736_, v___y_738_, v_binderInfo_735_);
v_tag_752_ = 0;
struct lean_results_1 _res = {v___x_751_, v_tag_752_};
return _res;
}
else
{
uint8_t v_tag_753_; 
lean_dec(v___y_738_);
lean_dec(v___y_736_);
v_tag_753_ = 0;
struct lean_results_1 _res = {v_e_665_, v_tag_753_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_736_);
lean_dec_ref_known(v_e_665_, 3);
struct lean_results_1 _res = {v___y_738_, v___y_739_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_665_, 3);
struct lean_results_1 _res = {v___y_736_, v___y_737_};
return _res;
}
}
case 8:
{
lean_object* v___x_754_; 
lean_dec_ref_known(v_e_665_, 4);
v___x_754_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__3, &l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__3);
return l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2(v___x_754_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
}
case 10:
{
lean_object* v_data_757_; lean_object* v_expr_758_; lean_object* v___y_759_; uint8_t v___y_760_; 
v_data_757_ = lean_ctor_get(v_e_665_, 0);
v_expr_758_ = lean_ctor_get(v_e_665_, 1);
lean_inc_ref(v_expr_758_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_664_, v_expr_758_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v___y_759_ = _res.v0;
v___y_760_ = _res.v1;
}
if (v___y_760_ == 0)
{
size_t v___x_761_; size_t v___x_762_; uint8_t v___x_763_; 
v___x_761_ = lean_ptr_addr(v_expr_758_);
v___x_762_ = lean_ptr_addr(v___y_759_);
v___x_763_ = lean_usize_dec_eq(v___x_761_, v___x_762_);
if (v___x_763_ == 0)
{
lean_object* v___x_764_; uint8_t v_tag_765_; 
lean_inc(v_data_757_);
lean_dec_ref_known(v_e_665_, 2);
v___x_764_ = l_Lean_Expr_mdata___override(v_data_757_, v___y_759_);
v_tag_765_ = 0;
struct lean_results_1 _res = {v___x_764_, v_tag_765_};
return _res;
}
else
{
uint8_t v_tag_766_; 
lean_dec(v___y_759_);
v_tag_766_ = 0;
struct lean_results_1 _res = {v_e_665_, v_tag_766_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_665_, 2);
struct lean_results_1 _res = {v___y_759_, v___y_760_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_767_; lean_object* v_idx_768_; lean_object* v_struct_769_; lean_object* v___y_770_; uint8_t v___y_771_; 
v_typeName_767_ = lean_ctor_get(v_e_665_, 0);
v_idx_768_ = lean_ctor_get(v_e_665_, 1);
v_struct_769_ = lean_ctor_get(v_e_665_, 2);
lean_inc_ref(v_struct_769_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_664_, v_struct_769_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
size_t v___x_772_; size_t v___x_773_; uint8_t v___x_774_; 
v___x_772_ = lean_ptr_addr(v_struct_769_);
v___x_773_ = lean_ptr_addr(v___y_770_);
v___x_774_ = lean_usize_dec_eq(v___x_772_, v___x_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; uint8_t v_tag_776_; 
lean_inc(v_idx_768_);
lean_inc(v_typeName_767_);
lean_dec_ref_known(v_e_665_, 3);
v___x_775_ = l_Lean_Expr_proj___override(v_typeName_767_, v_idx_768_, v___y_770_);
v_tag_776_ = 0;
struct lean_results_1 _res = {v___x_775_, v_tag_776_};
return _res;
}
else
{
uint8_t v_tag_777_; 
lean_dec(v___y_770_);
v_tag_777_ = 0;
struct lean_results_1 _res = {v_e_665_, v_tag_777_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_665_, 3);
struct lean_results_1 _res = {v___y_770_, v___y_771_};
return _res;
}
}
default: 
{
uint8_t v_tag_778_; 
v_tag_778_ = 0;
struct lean_results_1 _res = {v_e_665_, v_tag_778_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_goApp(uint8_t v_pu_779_, lean_object* v_e_780_, uint8_t v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_){
_start:
{
if (lean_ptr_tag(v_e_780_) == 5)
{
lean_object* v_fn_788_; lean_object* v_arg_789_; lean_object* v___y_790_; uint8_t v___y_791_; 
v_fn_788_ = lean_ctor_get(v_e_780_, 0);
v_arg_789_ = lean_ctor_get(v_e_780_, 1);
lean_inc_ref(v_fn_788_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_goApp(v_pu_779_, v_fn_788_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_);
v___y_790_ = _res.v0;
v___y_791_ = _res.v1;
}
if (v___y_791_ == 0)
{
lean_object* v___y_792_; uint8_t v___y_793_; 
lean_inc_ref(v_arg_789_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_779_, v_arg_789_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_);
v___y_792_ = _res.v0;
v___y_793_ = _res.v1;
}
if (v___y_793_ == 0)
{
size_t v___x_794_; size_t v___x_795_; uint8_t v___x_796_; 
v___x_794_ = lean_ptr_addr(v_fn_788_);
v___x_795_ = lean_ptr_addr(v___y_790_);
v___x_796_ = lean_usize_dec_eq(v___x_794_, v___x_795_);
if (v___x_796_ == 0)
{
lean_object* v___x_797_; uint8_t v_tag_798_; 
lean_dec_ref_known(v_e_780_, 2);
v___x_797_ = l_Lean_Expr_app___override(v___y_790_, v___y_792_);
v_tag_798_ = 0;
struct lean_results_1 _res = {v___x_797_, v_tag_798_};
return _res;
}
else
{
size_t v___x_799_; size_t v___x_800_; uint8_t v___x_801_; 
v___x_799_ = lean_ptr_addr(v_arg_789_);
v___x_800_ = lean_ptr_addr(v___y_792_);
v___x_801_ = lean_usize_dec_eq(v___x_799_, v___x_800_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; uint8_t v_tag_803_; 
lean_dec_ref_known(v_e_780_, 2);
v___x_802_ = l_Lean_Expr_app___override(v___y_790_, v___y_792_);
v_tag_803_ = 0;
struct lean_results_1 _res = {v___x_802_, v_tag_803_};
return _res;
}
else
{
uint8_t v_tag_804_; 
lean_dec(v___y_792_);
lean_dec(v___y_790_);
v_tag_804_ = 0;
struct lean_results_1 _res = {v_e_780_, v_tag_804_};
return _res;
}
}
}
else
{
lean_dec(v___y_790_);
lean_dec_ref_known(v_e_780_, 2);
struct lean_results_1 _res = {v___y_792_, v___y_793_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_780_, 2);
struct lean_results_1 _res = {v___y_790_, v___y_791_};
return _res;
}
}
else
{
return l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_779_, v_e_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_goApp___boxed(lean_object* v_pu_807_, lean_object* v_e_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_){
_start:
{
uint8_t v_pu_boxed_816_; uint8_t v_a_boxed_817_; lean_object* v_res_818_; 
v_pu_boxed_816_ = lean_unbox(v_pu_807_);
v_a_boxed_817_ = lean_unbox(v_a_809_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_goApp(v_pu_boxed_816_, v_e_808_, v_a_boxed_817_, v_a_810_, v_a_811_, v_a_812_, v_a_813_, v_a_814_);
v_res_818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_818_, 0, _res.v0);
}
lean_dec(v_a_814_);
lean_dec_ref(v_a_813_);
lean_dec(v_a_812_);
lean_dec_ref(v_a_811_);
lean_dec(v_a_810_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___boxed(lean_object* v_pu_819_, lean_object* v_e_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
uint8_t v_pu_boxed_828_; uint8_t v_a_boxed_829_; lean_object* v_res_830_; 
v_pu_boxed_828_ = lean_unbox(v_pu_819_);
v_a_boxed_829_ = lean_unbox(v_a_821_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_boxed_828_, v_e_820_, v_a_boxed_829_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_);
v_res_830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_830_, 0, _res.v0);
}
lean_dec(v_a_826_);
lean_dec_ref(v_a_825_);
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
lean_dec(v_a_822_);
return v_res_830_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1(lean_object* v_00_u03b2_831_, lean_object* v_m_832_, lean_object* v_a_833_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___redArg(v_m_832_, v_a_833_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___boxed(lean_object* v_00_u03b2_835_, lean_object* v_m_836_, lean_object* v_a_837_){
_start:
{
lean_object* v_res_838_; 
v_res_838_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1(v_00_u03b2_835_, v_m_836_, v_a_837_);
lean_dec(v_a_837_);
lean_dec_ref(v_m_836_);
return v_res_838_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1(lean_object* v_00_u03b2_839_, lean_object* v_a_840_, lean_object* v_x_841_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1___redArg(v_a_840_, v_x_841_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_843_, lean_object* v_a_844_, lean_object* v_x_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1_spec__1(v_00_u03b2_843_, v_a_844_, v_x_845_);
lean_dec(v_x_845_);
lean_dec(v_a_844_);
return v_res_846_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(uint8_t v_pu_847_, lean_object* v_e_848_, uint8_t v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_){
_start:
{
lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v___x_856_ = lean_box(v_pu_847_);
v___x_857_ = lean_obj_tag_nat(v___x_856_);
lean_dec(v___x_856_);
v___x_858_ = lean_unsigned_to_nat(1u);
v___x_859_ = lean_nat_dec_eq(v___x_857_, v___x_858_);
if (v___x_859_ == 0)
{
return l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go(v_pu_847_, v_e_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
}
else
{
uint8_t v_tag_862_; 
v_tag_862_ = 0;
struct lean_results_1 _res = {v_e_848_, v_tag_862_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr___boxed(lean_object* v_pu_863_, lean_object* v_e_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_){
_start:
{
uint8_t v_pu_boxed_872_; uint8_t v_a_boxed_873_; lean_object* v_res_874_; 
v_pu_boxed_872_ = lean_unbox(v_pu_863_);
v_a_boxed_873_ = lean_unbox(v_a_865_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(v_pu_boxed_872_, v_e_864_, v_a_boxed_873_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_);
v_res_874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_874_, 0, _res.v0);
}
lean_dec(v_a_870_);
lean_dec_ref(v_a_869_);
lean_dec(v_a_868_);
lean_dec_ref(v_a_867_);
lean_dec(v_a_866_);
return v_res_874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeParam(uint8_t v_pu_875_, lean_object* v_p_876_, uint8_t v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_){
_start:
{
lean_object* v_fvarId_884_; lean_object* v_binderName_885_; lean_object* v_type_886_; uint8_t v_borrow_887_; lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_915_; 
v_fvarId_884_ = lean_ctor_get(v_p_876_, 0);
v_binderName_885_ = lean_ctor_get(v_p_876_, 1);
v_type_886_ = lean_ctor_get(v_p_876_, 2);
v_borrow_887_ = lean_ctor_get_uint8(v_p_876_, sizeof(void*)*3);
v_isSharedCheck_915_ = !lean_is_exclusive(v_p_876_);
if (v_isSharedCheck_915_ == 0)
{
v___x_889_ = v_p_876_;
v_isShared_890_ = v_isSharedCheck_915_;
goto v_resetjp_888_;
}
else
{
lean_inc(v_type_886_);
lean_inc(v_binderName_885_);
lean_inc(v_fvarId_884_);
lean_dec(v_p_876_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_915_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
lean_object* v___y_891_; uint8_t v___y_892_; lean_object* v___y_893_; uint8_t v___y_894_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___redArg(v_binderName_885_, v_a_877_, v_a_880_);
v___y_891_ = _res.v0;
v___y_892_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(v_pu_875_, v_type_886_, v_a_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_);
v___y_893_ = _res.v0;
v___y_894_ = _res.v1;
}
if (v___y_894_ == 0)
{
lean_object* v___y_895_; uint8_t v___y_896_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___redArg(v_fvarId_884_, v_a_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_);
v___y_895_ = _res.v0;
v___y_896_ = _res.v1;
}
if (v___y_896_ == 0)
{
lean_object* v___x_898_; 
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 2, v___y_893_);
lean_ctor_set(v___x_889_, 1, v___y_891_);
lean_ctor_set(v___x_889_, 0, v___y_895_);
v___x_898_ = v___x_889_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v___y_895_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v___y_891_);
lean_ctor_set(v_reuseFailAlloc_912_, 2, v___y_893_);
lean_ctor_set_uint8(v_reuseFailAlloc_912_, sizeof(void*)*3, v_borrow_887_);
v___x_898_ = v_reuseFailAlloc_912_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
lean_object* v___x_899_; lean_object* v_lctx_900_; lean_object* v_nextIdx_901_; lean_object* v___x_903_; uint8_t v_isShared_904_; uint8_t v_isSharedCheck_911_; 
v___x_899_ = lean_st_ref_take(v_a_880_);
v_lctx_900_ = lean_ctor_get(v___x_899_, 0);
v_nextIdx_901_ = lean_ctor_get(v___x_899_, 1);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_899_);
if (v_isSharedCheck_911_ == 0)
{
v___x_903_ = v___x_899_;
v_isShared_904_ = v_isSharedCheck_911_;
goto v_resetjp_902_;
}
else
{
lean_inc(v_nextIdx_901_);
lean_inc(v_lctx_900_);
lean_dec(v___x_899_);
v___x_903_ = lean_box(0);
v_isShared_904_ = v_isSharedCheck_911_;
goto v_resetjp_902_;
}
v_resetjp_902_:
{
lean_object* v___x_905_; lean_object* v___x_907_; 
lean_inc_ref(v___x_898_);
v___x_905_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_875_, v_lctx_900_, v___x_898_);
if (v_isShared_904_ == 0)
{
lean_ctor_set(v___x_903_, 0, v___x_905_);
v___x_907_ = v___x_903_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v___x_905_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v_nextIdx_901_);
v___x_907_ = v_reuseFailAlloc_910_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
lean_object* v___x_908_; uint8_t v_tag_909_; 
v___x_908_ = lean_st_ref_put(v_a_880_, v___x_907_);
v_tag_909_ = 0;
struct lean_results_1 _res = {v___x_898_, v_tag_909_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_913_; 
lean_dec(v___y_893_);
lean_dec(v___y_891_);
lean_del_object(v___x_889_);
v_tag_913_ = 1;
struct lean_results_1 _res = {v___y_895_, v_tag_913_};
return _res;
}
}
else
{
uint8_t v_tag_914_; 
lean_dec(v___y_891_);
lean_del_object(v___x_889_);
lean_dec(v_fvarId_884_);
v_tag_914_ = 1;
struct lean_results_1 _res = {v___y_893_, v_tag_914_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeParam___boxed(lean_object* v_pu_916_, lean_object* v_p_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_){
_start:
{
uint8_t v_pu_boxed_925_; uint8_t v_a_boxed_926_; lean_object* v_res_927_; 
v_pu_boxed_925_ = lean_unbox(v_pu_916_);
v_a_boxed_926_ = lean_unbox(v_a_918_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeParam(v_pu_boxed_925_, v_p_917_, v_a_boxed_926_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v_res_927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_927_, 0, _res.v0);
}
lean_dec(v_a_923_);
lean_dec_ref(v_a_922_);
lean_dec(v_a_921_);
lean_dec_ref(v_a_920_);
lean_dec(v_a_919_);
return v_res_927_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeArg(uint8_t v_pu_928_, lean_object* v_arg_929_, uint8_t v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
switch(lean_obj_tag(v_arg_929_))
{
case 0:
{
uint8_t v_tag_937_; 
v_tag_937_ = 0;
struct lean_results_1 _res = {v_arg_929_, v_tag_937_};
return _res;
}
case 1:
{
lean_object* v_fvarId_938_; lean_object* v___x_939_; lean_object* v___x_940_; 
v_fvarId_938_ = lean_ctor_get(v_arg_929_, 0);
v___x_939_ = lean_st_ref_get(v_a_931_);
v___x_940_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__1___redArg(v___x_939_, v_fvarId_938_);
lean_dec(v___x_939_);
if (!lean_is_scalar(v___x_940_))
{
lean_object* v_val_942_; 
lean_dec_ref_known(v_arg_929_, 1);
v_val_942_ = lean_ctor_get(v___x_940_, 0);
lean_inc(v_val_942_);
lean_dec_ref_known(v___x_940_, 1);
switch(lean_obj_tag(v_val_942_))
{
case 0:
{
lean_object* v___x_943_; uint8_t v_tag_944_; 
v___x_943_ = lean_box(0);
v_tag_944_ = 0;
struct lean_results_1 _res = {v___x_943_, v_tag_944_};
return _res;
}
case 1:
{
lean_object* v_fvarId_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_953_; 
v_fvarId_945_ = lean_ctor_get(v_val_942_, 0);
v_isSharedCheck_953_ = !lean_is_exclusive(v_val_942_);
if (v_isSharedCheck_953_ == 0)
{
v___x_947_ = v_val_942_;
v_isShared_948_ = v_isSharedCheck_953_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_fvarId_945_);
lean_dec(v_val_942_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_953_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_950_; 
if (v_isShared_948_ == 0)
{
v___x_950_ = v___x_947_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_fvarId_945_);
v___x_950_ = v_reuseFailAlloc_952_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
uint8_t v_tag_951_; 
v_tag_951_ = 0;
struct lean_results_1 _res = {v___x_950_, v_tag_951_};
return _res;
}
}
}
case 2:
{
lean_object* v_expr_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_962_; 
v_expr_954_ = lean_ctor_get(v_val_942_, 0);
v_isSharedCheck_962_ = !lean_is_exclusive(v_val_942_);
if (v_isSharedCheck_962_ == 0)
{
v___x_956_ = v_val_942_;
v_isShared_957_ = v_isSharedCheck_962_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_expr_954_);
lean_dec(v_val_942_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_962_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v___x_959_; 
if (v_isShared_957_ == 0)
{
v___x_959_ = v___x_956_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_expr_954_);
v___x_959_ = v_reuseFailAlloc_961_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
uint8_t v_tag_960_; 
v_tag_960_ = 0;
struct lean_results_1 _res = {v___x_959_, v_tag_960_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_941_; 
v_tag_941_ = 0;
struct lean_results_1 _res = {v_arg_929_, v_tag_941_};
return _res;
}
}
case 2:
{
lean_object* v_expr_963_; lean_object* v___y_964_; uint8_t v___y_965_; 
v_expr_963_ = lean_ctor_get(v_arg_929_, 0);
lean_inc_ref(v_expr_963_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(v_pu_928_, v_expr_963_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_, v_a_935_);
v___y_964_ = _res.v0;
v___y_965_ = _res.v1;
}
if (v___y_965_ == 0)
{
lean_object* v___x_966_; uint8_t v_tag_967_; 
v___x_966_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateTypeImp(v_pu_928_, v_arg_929_, v___y_964_);
v_tag_967_ = 0;
struct lean_results_1 _res = {v___x_966_, v_tag_967_};
return _res;
}
else
{
uint8_t v_tag_968_; 
lean_dec_ref_known(v_arg_929_, 1);
v_tag_968_ = 1;
struct lean_results_1 _res = {v___y_964_, v_tag_968_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeArg___boxed(lean_object* v_pu_969_, lean_object* v_arg_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_){
_start:
{
uint8_t v_pu_boxed_978_; uint8_t v_a_boxed_979_; lean_object* v_res_980_; 
v_pu_boxed_978_ = lean_unbox(v_pu_969_);
v_a_boxed_979_ = lean_unbox(v_a_971_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArg(v_pu_boxed_978_, v_arg_970_, v_a_boxed_979_, v_a_972_, v_a_973_, v_a_974_, v_a_975_, v_a_976_);
v_res_980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_980_, 0, _res.v0);
}
lean_dec(v_a_976_);
lean_dec_ref(v_a_975_);
lean_dec(v_a_974_);
lean_dec_ref(v_a_973_);
lean_dec(v_a_972_);
return v_res_980_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeArgs_spec__0(uint8_t v_pu_981_, size_t v_sz_982_, size_t v_i_983_, lean_object* v_bs_984_, uint8_t v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_){
_start:
{
uint8_t v___x_992_; 
v___x_992_ = lean_usize_dec_lt(v_i_983_, v_sz_982_);
if (v___x_992_ == 0)
{
uint8_t v_tag_993_; 
v_tag_993_ = 0;
struct lean_results_1 _res = {v_bs_984_, v_tag_993_};
return _res;
}
else
{
lean_object* v_v_994_; lean_object* v___x_995_; lean_object* v_bs_x27_996_; lean_object* v___y_997_; uint8_t v___y_998_; 
v_v_994_ = lean_array_uget(v_bs_984_, v_i_983_);
v___x_995_ = lean_unsigned_to_nat(0u);
v_bs_x27_996_ = lean_array_uset(v_bs_984_, v_i_983_, v___x_995_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArg(v_pu_981_, v_v_994_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_);
v___y_997_ = _res.v0;
v___y_998_ = _res.v1;
}
if (v___y_998_ == 0)
{
size_t v___x_999_; size_t v___x_1000_; lean_object* v___x_1001_; 
v___x_999_ = ((size_t)1ULL);
v___x_1000_ = lean_usize_add(v_i_983_, v___x_999_);
v___x_1001_ = lean_array_uset(v_bs_x27_996_, v_i_983_, v___y_997_);
v_i_983_ = v___x_1000_;
v_bs_984_ = v___x_1001_;
goto _start;
}
else
{
uint8_t v_tag_1004_; 
lean_dec_ref(v_bs_x27_996_);
v_tag_1004_ = 1;
struct lean_results_1 _res = {v___y_997_, v_tag_1004_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeArgs_spec__0___boxed(lean_object* v_pu_1005_, lean_object* v_sz_1006_, lean_object* v_i_1007_, lean_object* v_bs_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_){
_start:
{
uint8_t v_pu_boxed_1016_; size_t v_sz_boxed_1017_; size_t v_i_boxed_1018_; uint8_t v___y_238__boxed_1019_; lean_object* v_res_1020_; 
v_pu_boxed_1016_ = lean_unbox(v_pu_1005_);
v_sz_boxed_1017_ = lean_unbox_usize(v_sz_1006_);
lean_dec(v_sz_1006_);
v_i_boxed_1018_ = lean_unbox_usize(v_i_1007_);
lean_dec(v_i_1007_);
v___y_238__boxed_1019_ = lean_unbox(v___y_1009_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeArgs_spec__0(v_pu_boxed_1016_, v_sz_boxed_1017_, v_i_boxed_1018_, v_bs_1008_, v___y_238__boxed_1019_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_);
v_res_1020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1020_, 0, _res.v0);
}
lean_dec(v___y_1014_);
lean_dec_ref(v___y_1013_);
lean_dec(v___y_1012_);
lean_dec_ref(v___y_1011_);
lean_dec(v___y_1010_);
return v_res_1020_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeArgs(uint8_t v_pu_1021_, lean_object* v_args_1022_, uint8_t v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_){
_start:
{
size_t v_sz_1030_; size_t v___x_1031_; 
v_sz_1030_ = lean_array_size(v_args_1022_);
v___x_1031_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeArgs_spec__0(v_pu_1021_, v_sz_1030_, v___x_1031_, v_args_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeArgs___boxed(lean_object* v_pu_1034_, lean_object* v_args_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_){
_start:
{
uint8_t v_pu_boxed_1043_; uint8_t v_a_boxed_1044_; lean_object* v_res_1045_; 
v_pu_boxed_1043_ = lean_unbox(v_pu_1034_);
v_a_boxed_1044_ = lean_unbox(v_a_1036_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_boxed_1043_, v_args_1035_, v_a_boxed_1044_, v_a_1037_, v_a_1038_, v_a_1039_, v_a_1040_, v_a_1041_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
lean_dec(v_a_1041_);
lean_dec_ref(v_a_1040_);
lean_dec(v_a_1039_);
lean_dec_ref(v_a_1038_);
lean_dec(v_a_1037_);
return v_res_1045_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeLetValue(uint8_t v_pu_1046_, lean_object* v_e_1047_, uint8_t v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_fvarId_1056_; lean_object* v___y_1057_; lean_object* v_args_1067_; uint8_t v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; lean_object* v___y_1072_; lean_object* v___y_1073_; 
switch(lean_obj_tag(v_e_1047_))
{
case 2:
{
lean_object* v_struct_1079_; uint8_t v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
v_struct_1079_ = lean_ctor_get(v_e_1047_, 2);
v___x_1080_ = 1;
v___x_1081_ = lean_st_ref_get(v_a_1049_);
lean_inc(v_struct_1079_);
v___x_1082_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1081_, v_struct_1079_, v___x_1080_);
lean_dec(v___x_1081_);
if (!lean_is_scalar(v___x_1082_))
{
lean_object* v_fvarId_1083_; lean_object* v___x_1084_; uint8_t v_tag_1085_; 
v_fvarId_1083_ = lean_ctor_get(v___x_1082_, 0);
lean_inc(v_fvarId_1083_);
lean_dec_ref_known(v___x_1082_, 1);
v___x_1084_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1046_, v_e_1047_, v_fvarId_1083_);
v_tag_1085_ = 0;
struct lean_results_1 _res = {v___x_1084_, v_tag_1085_};
return _res;
}
else
{
lean_object* v___x_1086_; uint8_t v_tag_1087_; 
lean_dec_ref_known(v_e_1047_, 3);
v___x_1086_ = lean_box(1);
v_tag_1087_ = 0;
struct lean_results_1 _res = {v___x_1086_, v_tag_1087_};
return _res;
}
}
case 3:
{
lean_object* v_args_1088_; lean_object* v___y_1089_; uint8_t v___y_1090_; 
v_args_1088_ = lean_ctor_get(v_e_1047_, 2);
lean_inc_ref(v_args_1088_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_1046_, v_args_1088_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_);
v___y_1089_ = _res.v0;
v___y_1090_ = _res.v1;
}
if (v___y_1090_ == 0)
{
lean_object* v___x_1091_; uint8_t v_tag_1092_; 
v___x_1091_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1047_, v___y_1089_);
v_tag_1092_ = 0;
struct lean_results_1 _res = {v___x_1091_, v_tag_1092_};
return _res;
}
else
{
uint8_t v_tag_1093_; 
lean_dec_ref_known(v_e_1047_, 3);
v_tag_1093_ = 1;
struct lean_results_1 _res = {v___y_1089_, v_tag_1093_};
return _res;
}
}
case 4:
{
lean_object* v_fvarId_1094_; lean_object* v_args_1095_; uint8_t v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v_fvarId_1094_ = lean_ctor_get(v_e_1047_, 0);
v_args_1095_ = lean_ctor_get(v_e_1047_, 1);
v___x_1096_ = 1;
v___x_1097_ = lean_st_ref_get(v_a_1049_);
lean_inc(v_fvarId_1094_);
v___x_1098_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1097_, v_fvarId_1094_, v___x_1096_);
lean_dec(v___x_1097_);
if (!lean_is_scalar(v___x_1098_))
{
lean_object* v_fvarId_1099_; lean_object* v___y_1100_; uint8_t v___y_1101_; 
v_fvarId_1099_ = lean_ctor_get(v___x_1098_, 0);
lean_inc(v_fvarId_1099_);
lean_dec_ref_known(v___x_1098_, 1);
lean_inc_ref(v_args_1095_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_1046_, v_args_1095_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_);
v___y_1100_ = _res.v0;
v___y_1101_ = _res.v1;
}
if (v___y_1101_ == 0)
{
lean_object* v___x_1102_; uint8_t v_tag_1103_; 
v___x_1102_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateFVarImp___redArg(v_e_1047_, v_fvarId_1099_, v___y_1100_);
v_tag_1103_ = 0;
struct lean_results_1 _res = {v___x_1102_, v_tag_1103_};
return _res;
}
else
{
uint8_t v_tag_1104_; 
lean_dec(v_fvarId_1099_);
lean_dec_ref_known(v_e_1047_, 2);
v_tag_1104_ = 1;
struct lean_results_1 _res = {v___y_1100_, v_tag_1104_};
return _res;
}
}
else
{
lean_object* v___x_1105_; uint8_t v_tag_1106_; 
lean_dec_ref_known(v_e_1047_, 2);
v___x_1105_ = lean_box(1);
v_tag_1106_ = 0;
struct lean_results_1 _res = {v___x_1105_, v_tag_1106_};
return _res;
}
}
case 5:
{
lean_object* v_args_1107_; lean_object* v___y_1108_; uint8_t v___y_1109_; 
v_args_1107_ = lean_ctor_get(v_e_1047_, 1);
lean_inc_ref(v_args_1107_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_1046_, v_args_1107_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
if (v___y_1109_ == 0)
{
lean_object* v___x_1110_; uint8_t v_tag_1111_; 
v___x_1110_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1047_, v___y_1108_);
v_tag_1111_ = 0;
struct lean_results_1 _res = {v___x_1110_, v_tag_1111_};
return _res;
}
else
{
uint8_t v_tag_1112_; 
lean_dec_ref_known(v_e_1047_, 2);
v_tag_1112_ = 1;
struct lean_results_1 _res = {v___y_1108_, v_tag_1112_};
return _res;
}
}
case 6:
{
lean_object* v_var_1113_; 
v_var_1113_ = lean_ctor_get(v_e_1047_, 1);
lean_inc(v_var_1113_);
v_fvarId_1056_ = v_var_1113_;
v___y_1057_ = v_a_1049_;
goto v___jp_1055_;
}
case 7:
{
lean_object* v_var_1114_; 
v_var_1114_ = lean_ctor_get(v_e_1047_, 1);
lean_inc(v_var_1114_);
v_fvarId_1056_ = v_var_1114_;
v___y_1057_ = v_a_1049_;
goto v___jp_1055_;
}
case 8:
{
lean_object* v_var_1115_; uint8_t v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v_var_1115_ = lean_ctor_get(v_e_1047_, 2);
v___x_1116_ = 1;
v___x_1117_ = lean_st_ref_get(v_a_1049_);
lean_inc(v_var_1115_);
v___x_1118_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1117_, v_var_1115_, v___x_1116_);
lean_dec(v___x_1117_);
if (!lean_is_scalar(v___x_1118_))
{
lean_object* v_fvarId_1119_; lean_object* v___x_1120_; uint8_t v_tag_1121_; 
v_fvarId_1119_ = lean_ctor_get(v___x_1118_, 0);
lean_inc(v_fvarId_1119_);
lean_dec_ref_known(v___x_1118_, 1);
v___x_1120_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1046_, v_e_1047_, v_fvarId_1119_);
v_tag_1121_ = 0;
struct lean_results_1 _res = {v___x_1120_, v_tag_1121_};
return _res;
}
else
{
lean_object* v___x_1122_; uint8_t v_tag_1123_; 
lean_dec_ref_known(v_e_1047_, 3);
v___x_1122_ = lean_box(1);
v_tag_1123_ = 0;
struct lean_results_1 _res = {v___x_1122_, v_tag_1123_};
return _res;
}
}
case 9:
{
lean_object* v_args_1124_; 
v_args_1124_ = lean_ctor_get(v_e_1047_, 1);
lean_inc_ref(v_args_1124_);
v_args_1067_ = v_args_1124_;
v___y_1068_ = v_a_1048_;
v___y_1069_ = v_a_1049_;
v___y_1070_ = v_a_1050_;
v___y_1071_ = v_a_1051_;
v___y_1072_ = v_a_1052_;
v___y_1073_ = v_a_1053_;
goto v___jp_1066_;
}
case 10:
{
lean_object* v_args_1125_; 
v_args_1125_ = lean_ctor_get(v_e_1047_, 1);
lean_inc_ref(v_args_1125_);
v_args_1067_ = v_args_1125_;
v___y_1068_ = v_a_1048_;
v___y_1069_ = v_a_1049_;
v___y_1070_ = v_a_1050_;
v___y_1071_ = v_a_1051_;
v___y_1072_ = v_a_1052_;
v___y_1073_ = v_a_1053_;
goto v___jp_1066_;
}
case 11:
{
lean_object* v_n_1126_; lean_object* v_var_1127_; uint8_t v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; 
v_n_1126_ = lean_ctor_get(v_e_1047_, 0);
lean_inc(v_n_1126_);
v_var_1127_ = lean_ctor_get(v_e_1047_, 1);
v___x_1128_ = 1;
v___x_1129_ = lean_st_ref_get(v_a_1049_);
lean_inc(v_var_1127_);
v___x_1130_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1129_, v_var_1127_, v___x_1128_);
lean_dec(v___x_1129_);
if (!lean_is_scalar(v___x_1130_))
{
lean_object* v_fvarId_1131_; lean_object* v___x_1132_; uint8_t v_tag_1133_; 
v_fvarId_1131_ = lean_ctor_get(v___x_1130_, 0);
lean_inc(v_fvarId_1131_);
lean_dec_ref_known(v___x_1130_, 1);
v___x_1132_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateResetImp___redArg(v_e_1047_, v_n_1126_, v_fvarId_1131_);
v_tag_1133_ = 0;
struct lean_results_1 _res = {v___x_1132_, v_tag_1133_};
return _res;
}
else
{
lean_object* v___x_1134_; uint8_t v_tag_1135_; 
lean_dec_ref_known(v_e_1047_, 2);
lean_dec(v_n_1126_);
v___x_1134_ = lean_box(1);
v_tag_1135_ = 0;
struct lean_results_1 _res = {v___x_1134_, v_tag_1135_};
return _res;
}
}
case 12:
{
lean_object* v_var_1136_; lean_object* v_i_1137_; uint8_t v_updateHeader_1138_; lean_object* v_args_1139_; uint8_t v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; 
v_var_1136_ = lean_ctor_get(v_e_1047_, 0);
v_i_1137_ = lean_ctor_get(v_e_1047_, 1);
lean_inc_ref(v_i_1137_);
v_updateHeader_1138_ = lean_ctor_get_uint8(v_e_1047_, sizeof(void*)*3);
v_args_1139_ = lean_ctor_get(v_e_1047_, 2);
v___x_1140_ = 1;
v___x_1141_ = lean_st_ref_get(v_a_1049_);
lean_inc(v_var_1136_);
v___x_1142_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1141_, v_var_1136_, v___x_1140_);
lean_dec(v___x_1141_);
if (!lean_is_scalar(v___x_1142_))
{
lean_object* v_fvarId_1143_; lean_object* v___y_1144_; uint8_t v___y_1145_; 
v_fvarId_1143_ = lean_ctor_get(v___x_1142_, 0);
lean_inc(v_fvarId_1143_);
lean_dec_ref_known(v___x_1142_, 1);
lean_inc_ref(v_args_1139_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_1046_, v_args_1139_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_);
v___y_1144_ = _res.v0;
v___y_1145_ = _res.v1;
}
if (v___y_1145_ == 0)
{
lean_object* v___x_1146_; uint8_t v_tag_1147_; 
v___x_1146_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateReuseImp___redArg(v_e_1047_, v_fvarId_1143_, v_i_1137_, v_updateHeader_1138_, v___y_1144_);
v_tag_1147_ = 0;
struct lean_results_1 _res = {v___x_1146_, v_tag_1147_};
return _res;
}
else
{
uint8_t v_tag_1148_; 
lean_dec(v_fvarId_1143_);
lean_dec_ref(v_i_1137_);
lean_dec_ref_known(v_e_1047_, 3);
v_tag_1148_ = 1;
struct lean_results_1 _res = {v___y_1144_, v_tag_1148_};
return _res;
}
}
else
{
lean_object* v___x_1149_; uint8_t v_tag_1150_; 
lean_dec_ref(v_i_1137_);
lean_dec_ref_known(v_e_1047_, 3);
v___x_1149_ = lean_box(1);
v_tag_1150_ = 0;
struct lean_results_1 _res = {v___x_1149_, v_tag_1150_};
return _res;
}
}
case 13:
{
lean_object* v_ty_1151_; lean_object* v_fvarId_1152_; uint8_t v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v_ty_1151_ = lean_ctor_get(v_e_1047_, 0);
lean_inc_ref(v_ty_1151_);
v_fvarId_1152_ = lean_ctor_get(v_e_1047_, 1);
v___x_1153_ = 1;
v___x_1154_ = lean_st_ref_get(v_a_1049_);
lean_inc(v_fvarId_1152_);
v___x_1155_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1154_, v_fvarId_1152_, v___x_1153_);
lean_dec(v___x_1154_);
if (!lean_is_scalar(v___x_1155_))
{
lean_object* v_fvarId_1156_; lean_object* v___x_1157_; uint8_t v_tag_1158_; 
v_fvarId_1156_ = lean_ctor_get(v___x_1155_, 0);
lean_inc(v_fvarId_1156_);
lean_dec_ref_known(v___x_1155_, 1);
v___x_1157_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateBoxImp___redArg(v_e_1047_, v_ty_1151_, v_fvarId_1156_);
v_tag_1158_ = 0;
struct lean_results_1 _res = {v___x_1157_, v_tag_1158_};
return _res;
}
else
{
lean_object* v___x_1159_; uint8_t v_tag_1160_; 
lean_dec_ref_known(v_e_1047_, 2);
lean_dec_ref(v_ty_1151_);
v___x_1159_ = lean_box(1);
v_tag_1160_ = 0;
struct lean_results_1 _res = {v___x_1159_, v_tag_1160_};
return _res;
}
}
case 14:
{
lean_object* v_fvarId_1161_; uint8_t v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v_fvarId_1161_ = lean_ctor_get(v_e_1047_, 0);
v___x_1162_ = 1;
v___x_1163_ = lean_st_ref_get(v_a_1049_);
lean_inc(v_fvarId_1161_);
v___x_1164_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1163_, v_fvarId_1161_, v___x_1162_);
lean_dec(v___x_1163_);
if (!lean_is_scalar(v___x_1164_))
{
lean_object* v_fvarId_1165_; lean_object* v___x_1166_; uint8_t v_tag_1167_; 
v_fvarId_1165_ = lean_ctor_get(v___x_1164_, 0);
lean_inc(v_fvarId_1165_);
lean_dec_ref_known(v___x_1164_, 1);
v___x_1166_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateUnboxImp___redArg(v_e_1047_, v_fvarId_1165_);
v_tag_1167_ = 0;
struct lean_results_1 _res = {v___x_1166_, v_tag_1167_};
return _res;
}
else
{
lean_object* v___x_1168_; uint8_t v_tag_1169_; 
lean_dec_ref_known(v_e_1047_, 1);
v___x_1168_ = lean_box(1);
v_tag_1169_ = 0;
struct lean_results_1 _res = {v___x_1168_, v_tag_1169_};
return _res;
}
}
case 15:
{
lean_object* v_fvarId_1170_; uint8_t v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v_fvarId_1170_ = lean_ctor_get(v_e_1047_, 0);
v___x_1171_ = 1;
v___x_1172_ = lean_st_ref_get(v_a_1049_);
lean_inc(v_fvarId_1170_);
v___x_1173_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1172_, v_fvarId_1170_, v___x_1171_);
lean_dec(v___x_1172_);
if (!lean_is_scalar(v___x_1173_))
{
lean_object* v_fvarId_1174_; lean_object* v___x_1175_; uint8_t v_tag_1176_; 
v_fvarId_1174_ = lean_ctor_get(v___x_1173_, 0);
lean_inc(v_fvarId_1174_);
lean_dec_ref_known(v___x_1173_, 1);
v___x_1175_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateIsSharedImp___redArg(v_e_1047_, v_fvarId_1174_);
v_tag_1176_ = 0;
struct lean_results_1 _res = {v___x_1175_, v_tag_1176_};
return _res;
}
else
{
lean_object* v___x_1177_; uint8_t v_tag_1178_; 
lean_dec_ref_known(v_e_1047_, 1);
v___x_1177_ = lean_box(1);
v_tag_1178_ = 0;
struct lean_results_1 _res = {v___x_1177_, v_tag_1178_};
return _res;
}
}
default: 
{
uint8_t v_tag_1179_; 
v_tag_1179_ = 0;
struct lean_results_1 _res = {v_e_1047_, v_tag_1179_};
return _res;
}
}
v___jp_1055_:
{
uint8_t v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1058_ = 1;
v___x_1059_ = lean_st_ref_get(v___y_1057_);
v___x_1060_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1059_, v_fvarId_1056_, v___x_1058_);
lean_dec(v___x_1059_);
if (!lean_is_scalar(v___x_1060_))
{
lean_object* v_fvarId_1061_; lean_object* v___x_1062_; uint8_t v_tag_1063_; 
v_fvarId_1061_ = lean_ctor_get(v___x_1060_, 0);
lean_inc(v_fvarId_1061_);
lean_dec_ref_known(v___x_1060_, 1);
v___x_1062_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1046_, v_e_1047_, v_fvarId_1061_);
v_tag_1063_ = 0;
struct lean_results_1 _res = {v___x_1062_, v_tag_1063_};
return _res;
}
else
{
lean_object* v___x_1064_; uint8_t v_tag_1065_; 
lean_dec(v_e_1047_);
v___x_1064_ = lean_box(1);
v_tag_1065_ = 0;
struct lean_results_1 _res = {v___x_1064_, v_tag_1065_};
return _res;
}
}
v___jp_1066_:
{
lean_object* v___y_1074_; uint8_t v___y_1075_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_1046_, v_args_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
v___y_1074_ = _res.v0;
v___y_1075_ = _res.v1;
}
if (v___y_1075_ == 0)
{
lean_object* v___x_1076_; uint8_t v_tag_1077_; 
v___x_1076_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1047_, v___y_1074_);
v_tag_1077_ = 0;
struct lean_results_1 _res = {v___x_1076_, v_tag_1077_};
return _res;
}
else
{
uint8_t v_tag_1078_; 
lean_dec(v_e_1047_);
v_tag_1078_ = 1;
struct lean_results_1 _res = {v___y_1074_, v_tag_1078_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeLetValue___boxed(lean_object* v_pu_1180_, lean_object* v_e_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_){
_start:
{
uint8_t v_pu_boxed_1189_; uint8_t v_a_boxed_1190_; lean_object* v_res_1191_; 
v_pu_boxed_1189_ = lean_unbox(v_pu_1180_);
v_a_boxed_1190_ = lean_unbox(v_a_1182_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeLetValue(v_pu_boxed_1189_, v_e_1181_, v_a_boxed_1190_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_);
v_res_1191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1191_, 0, _res.v0);
}
lean_dec(v_a_1187_);
lean_dec_ref(v_a_1186_);
lean_dec(v_a_1185_);
lean_dec_ref(v_a_1184_);
lean_dec(v_a_1183_);
return v_res_1191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeLetDecl(uint8_t v_pu_1192_, lean_object* v_decl_1193_, uint8_t v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v_fvarId_1201_; lean_object* v_binderName_1202_; lean_object* v_type_1203_; lean_object* v_value_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1235_; 
v_fvarId_1201_ = lean_ctor_get(v_decl_1193_, 0);
v_binderName_1202_ = lean_ctor_get(v_decl_1193_, 1);
v_type_1203_ = lean_ctor_get(v_decl_1193_, 2);
v_value_1204_ = lean_ctor_get(v_decl_1193_, 3);
v_isSharedCheck_1235_ = !lean_is_exclusive(v_decl_1193_);
if (v_isSharedCheck_1235_ == 0)
{
v___x_1206_ = v_decl_1193_;
v_isShared_1207_ = v_isSharedCheck_1235_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_value_1204_);
lean_inc(v_type_1203_);
lean_inc(v_binderName_1202_);
lean_inc(v_fvarId_1201_);
lean_dec(v_decl_1193_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1235_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
lean_object* v___y_1208_; uint8_t v___y_1209_; lean_object* v___y_1210_; uint8_t v___y_1211_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___redArg(v_binderName_1202_, v_a_1194_, v_a_1197_);
v___y_1208_ = _res.v0;
v___y_1209_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(v_pu_1192_, v_type_1203_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_);
v___y_1210_ = _res.v0;
v___y_1211_ = _res.v1;
}
if (v___y_1211_ == 0)
{
lean_object* v___y_1212_; uint8_t v___y_1213_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeLetValue(v_pu_1192_, v_value_1204_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_);
v___y_1212_ = _res.v0;
v___y_1213_ = _res.v1;
}
if (v___y_1213_ == 0)
{
lean_object* v___y_1214_; uint8_t v___y_1215_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___redArg(v_fvarId_1201_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_);
v___y_1214_ = _res.v0;
v___y_1215_ = _res.v1;
}
if (v___y_1215_ == 0)
{
lean_object* v___x_1217_; 
if (v_isShared_1207_ == 0)
{
lean_ctor_set(v___x_1206_, 3, v___y_1212_);
lean_ctor_set(v___x_1206_, 2, v___y_1210_);
lean_ctor_set(v___x_1206_, 1, v___y_1208_);
lean_ctor_set(v___x_1206_, 0, v___y_1214_);
v___x_1217_ = v___x_1206_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v___y_1214_);
lean_ctor_set(v_reuseFailAlloc_1231_, 1, v___y_1208_);
lean_ctor_set(v_reuseFailAlloc_1231_, 2, v___y_1210_);
lean_ctor_set(v_reuseFailAlloc_1231_, 3, v___y_1212_);
v___x_1217_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
lean_object* v___x_1218_; lean_object* v_lctx_1219_; lean_object* v_nextIdx_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1230_; 
v___x_1218_ = lean_st_ref_take(v_a_1197_);
v_lctx_1219_ = lean_ctor_get(v___x_1218_, 0);
v_nextIdx_1220_ = lean_ctor_get(v___x_1218_, 1);
v_isSharedCheck_1230_ = !lean_is_exclusive(v___x_1218_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1222_ = v___x_1218_;
v_isShared_1223_ = v_isSharedCheck_1230_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_nextIdx_1220_);
lean_inc(v_lctx_1219_);
lean_dec(v___x_1218_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1230_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v___x_1224_; lean_object* v___x_1226_; 
lean_inc_ref(v___x_1217_);
v___x_1224_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v_pu_1192_, v_lctx_1219_, v___x_1217_);
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 0, v___x_1224_);
v___x_1226_ = v___x_1222_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v___x_1224_);
lean_ctor_set(v_reuseFailAlloc_1229_, 1, v_nextIdx_1220_);
v___x_1226_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
lean_object* v___x_1227_; uint8_t v_tag_1228_; 
v___x_1227_ = lean_st_ref_put(v_a_1197_, v___x_1226_);
v_tag_1228_ = 0;
struct lean_results_1 _res = {v___x_1217_, v_tag_1228_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1232_; 
lean_dec(v___y_1212_);
lean_dec(v___y_1210_);
lean_dec(v___y_1208_);
lean_del_object(v___x_1206_);
v_tag_1232_ = 1;
struct lean_results_1 _res = {v___y_1214_, v_tag_1232_};
return _res;
}
}
else
{
uint8_t v_tag_1233_; 
lean_dec(v___y_1210_);
lean_dec(v___y_1208_);
lean_del_object(v___x_1206_);
lean_dec(v_fvarId_1201_);
v_tag_1233_ = 1;
struct lean_results_1 _res = {v___y_1212_, v_tag_1233_};
return _res;
}
}
else
{
uint8_t v_tag_1234_; 
lean_dec(v___y_1208_);
lean_del_object(v___x_1206_);
lean_dec(v_value_1204_);
lean_dec(v_fvarId_1201_);
v_tag_1234_ = 1;
struct lean_results_1 _res = {v___y_1210_, v_tag_1234_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeLetDecl___boxed(lean_object* v_pu_1236_, lean_object* v_decl_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_){
_start:
{
uint8_t v_pu_boxed_1245_; uint8_t v_a_boxed_1246_; lean_object* v_res_1247_; 
v_pu_boxed_1245_ = lean_unbox(v_pu_1236_);
v_a_boxed_1246_ = lean_unbox(v_a_1238_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeLetDecl(v_pu_boxed_1245_, v_decl_1237_, v_a_boxed_1246_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_);
v_res_1247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1247_, 0, _res.v0);
}
lean_dec(v_a_1243_);
lean_dec_ref(v_a_1242_);
lean_dec(v_a_1241_);
lean_dec_ref(v_a_1240_);
lean_dec(v_a_1239_);
return v_res_1247_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0(uint8_t v_pu_1248_, size_t v_sz_1249_, size_t v_i_1250_, lean_object* v_bs_1251_, uint8_t v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_){
_start:
{
uint8_t v___x_1259_; 
v___x_1259_ = lean_usize_dec_lt(v_i_1250_, v_sz_1249_);
if (v___x_1259_ == 0)
{
uint8_t v_tag_1260_; 
v_tag_1260_ = 0;
struct lean_results_1 _res = {v_bs_1251_, v_tag_1260_};
return _res;
}
else
{
lean_object* v_v_1261_; lean_object* v___x_1262_; lean_object* v_bs_x27_1263_; lean_object* v___y_1264_; uint8_t v___y_1265_; 
v_v_1261_ = lean_array_uget(v_bs_1251_, v_i_1250_);
v___x_1262_ = lean_unsigned_to_nat(0u);
v_bs_x27_1263_ = lean_array_uset(v_bs_1251_, v_i_1250_, v___x_1262_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeParam(v_pu_1248_, v_v_1261_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_);
v___y_1264_ = _res.v0;
v___y_1265_ = _res.v1;
}
if (v___y_1265_ == 0)
{
size_t v___x_1266_; size_t v___x_1267_; lean_object* v___x_1268_; 
v___x_1266_ = ((size_t)1ULL);
v___x_1267_ = lean_usize_add(v_i_1250_, v___x_1266_);
v___x_1268_ = lean_array_uset(v_bs_x27_1263_, v_i_1250_, v___y_1264_);
v_i_1250_ = v___x_1267_;
v_bs_1251_ = v___x_1268_;
goto _start;
}
else
{
uint8_t v_tag_1271_; 
lean_dec_ref(v_bs_x27_1263_);
v_tag_1271_ = 1;
struct lean_results_1 _res = {v___y_1264_, v_tag_1271_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0___boxed(lean_object* v_pu_1272_, lean_object* v_sz_1273_, lean_object* v_i_1274_, lean_object* v_bs_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
uint8_t v_pu_boxed_1283_; size_t v_sz_boxed_1284_; size_t v_i_boxed_1285_; uint8_t v___y_23090__boxed_1286_; lean_object* v_res_1287_; 
v_pu_boxed_1283_ = lean_unbox(v_pu_1272_);
v_sz_boxed_1284_ = lean_unbox_usize(v_sz_1273_);
lean_dec(v_sz_1273_);
v_i_boxed_1285_ = lean_unbox_usize(v_i_1274_);
lean_dec(v_i_1274_);
v___y_23090__boxed_1286_ = lean_unbox(v___y_1276_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0(v_pu_boxed_1283_, v_sz_boxed_1284_, v_i_boxed_1285_, v_bs_1275_, v___y_23090__boxed_1286_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
v_res_1287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1287_, 0, _res.v0);
}
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
return v_res_1287_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeCode_spec__2(uint8_t v_pu_1288_, size_t v_sz_1289_, size_t v_i_1290_, lean_object* v_bs_1291_, uint8_t v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
uint8_t v___x_1299_; 
v___x_1299_ = lean_usize_dec_lt(v_i_1290_, v_sz_1289_);
if (v___x_1299_ == 0)
{
uint8_t v_tag_1300_; 
v_tag_1300_ = 0;
struct lean_results_1 _res = {v_bs_1291_, v_tag_1300_};
return _res;
}
else
{
lean_object* v_v_1301_; lean_object* v___x_1302_; lean_object* v_bs_x27_1303_; lean_object* v_a_1305_; 
v_v_1301_ = lean_array_uget(v_bs_1291_, v_i_1290_);
v___x_1302_ = lean_unsigned_to_nat(0u);
v_bs_x27_1303_ = lean_array_uset(v_bs_1291_, v_i_1290_, v___x_1302_);
switch(lean_obj_tag(v_v_1301_))
{
case 0:
{
lean_object* v_ctorName_1311_; lean_object* v_params_1312_; lean_object* v_code_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1327_; 
v_ctorName_1311_ = lean_ctor_get(v_v_1301_, 0);
v_params_1312_ = lean_ctor_get(v_v_1301_, 1);
v_code_1313_ = lean_ctor_get(v_v_1301_, 2);
v_isSharedCheck_1327_ = !lean_is_exclusive(v_v_1301_);
if (v_isSharedCheck_1327_ == 0)
{
v___x_1315_ = v_v_1301_;
v_isShared_1316_ = v_isSharedCheck_1327_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_code_1313_);
lean_inc(v_params_1312_);
lean_inc(v_ctorName_1311_);
lean_dec(v_v_1301_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1327_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
size_t v_sz_1317_; size_t v___x_1318_; lean_object* v___y_1319_; uint8_t v___y_1320_; 
v_sz_1317_ = lean_array_size(v_params_1312_);
v___x_1318_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0(v_pu_1288_, v_sz_1317_, v___x_1318_, v_params_1312_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
v___y_1319_ = _res.v0;
v___y_1320_ = _res.v1;
}
if (v___y_1320_ == 0)
{
lean_object* v___y_1321_; uint8_t v___y_1322_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1288_, v_code_1313_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
v___y_1321_ = _res.v0;
v___y_1322_ = _res.v1;
}
if (v___y_1322_ == 0)
{
lean_object* v___x_1324_; 
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 2, v___y_1321_);
lean_ctor_set(v___x_1315_, 1, v___y_1319_);
v___x_1324_ = v___x_1315_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v_ctorName_1311_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v___y_1319_);
lean_ctor_set(v_reuseFailAlloc_1325_, 2, v___y_1321_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
v_a_1305_ = v___x_1324_;
goto v___jp_1304_;
}
}
else
{
uint8_t v_tag_1326_; 
lean_dec(v___y_1319_);
lean_del_object(v___x_1315_);
lean_dec(v_ctorName_1311_);
lean_dec_ref(v_bs_x27_1303_);
v_tag_1326_ = 1;
struct lean_results_1 _res = {v___y_1321_, v_tag_1326_};
return _res;
}
}
else
{
lean_del_object(v___x_1315_);
lean_dec_ref(v_code_1313_);
lean_dec(v_ctorName_1311_);
lean_dec_ref(v_bs_x27_1303_);
struct lean_results_1 _res = {v___y_1319_, v___y_1320_};
return _res;
}
}
}
case 1:
{
lean_object* v_info_1328_; lean_object* v_code_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1339_; 
v_info_1328_ = lean_ctor_get(v_v_1301_, 0);
v_code_1329_ = lean_ctor_get(v_v_1301_, 1);
v_isSharedCheck_1339_ = !lean_is_exclusive(v_v_1301_);
if (v_isSharedCheck_1339_ == 0)
{
v___x_1331_ = v_v_1301_;
v_isShared_1332_ = v_isSharedCheck_1339_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_code_1329_);
lean_inc(v_info_1328_);
lean_dec(v_v_1301_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1339_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___y_1333_; uint8_t v___y_1334_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1288_, v_code_1329_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
v___y_1333_ = _res.v0;
v___y_1334_ = _res.v1;
}
if (v___y_1334_ == 0)
{
lean_object* v___x_1336_; 
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 1, v___y_1333_);
v___x_1336_ = v___x_1331_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v_info_1328_);
lean_ctor_set(v_reuseFailAlloc_1337_, 1, v___y_1333_);
v___x_1336_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
v_a_1305_ = v___x_1336_;
goto v___jp_1304_;
}
}
else
{
uint8_t v_tag_1338_; 
lean_del_object(v___x_1331_);
lean_dec_ref(v_info_1328_);
lean_dec_ref(v_bs_x27_1303_);
v_tag_1338_ = 1;
struct lean_results_1 _res = {v___y_1333_, v_tag_1338_};
return _res;
}
}
}
case 2:
{
lean_object* v_code_1340_; lean_object* v___x_1342_; uint8_t v_isShared_1343_; uint8_t v_isSharedCheck_1350_; 
v_code_1340_ = lean_ctor_get(v_v_1301_, 0);
v_isSharedCheck_1350_ = !lean_is_exclusive(v_v_1301_);
if (v_isSharedCheck_1350_ == 0)
{
v___x_1342_ = v_v_1301_;
v_isShared_1343_ = v_isSharedCheck_1350_;
goto v_resetjp_1341_;
}
else
{
lean_inc(v_code_1340_);
lean_dec(v_v_1301_);
v___x_1342_ = lean_box(0);
v_isShared_1343_ = v_isSharedCheck_1350_;
goto v_resetjp_1341_;
}
v_resetjp_1341_:
{
lean_object* v___y_1344_; uint8_t v___y_1345_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1288_, v_code_1340_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
if (v___y_1345_ == 0)
{
lean_object* v___x_1347_; 
if (v_isShared_1343_ == 0)
{
lean_ctor_set(v___x_1342_, 0, v___y_1344_);
v___x_1347_ = v___x_1342_;
goto v_reusejp_1346_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v___y_1344_);
v___x_1347_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1346_;
}
v_reusejp_1346_:
{
v_a_1305_ = v___x_1347_;
goto v___jp_1304_;
}
}
else
{
uint8_t v_tag_1349_; 
lean_del_object(v___x_1342_);
lean_dec_ref(v_bs_x27_1303_);
v_tag_1349_ = 1;
struct lean_results_1 _res = {v___y_1344_, v_tag_1349_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1304_:
{
size_t v___x_1306_; size_t v___x_1307_; lean_object* v___x_1308_; 
v___x_1306_ = ((size_t)1ULL);
v___x_1307_ = lean_usize_add(v_i_1290_, v___x_1306_);
v___x_1308_ = lean_array_uset(v_bs_x27_1303_, v_i_1290_, v_a_1305_);
v_i_1290_ = v___x_1307_;
v_bs_1291_ = v___x_1308_;
goto _start;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeCode(uint8_t v_pu_1351_, lean_object* v_code_1352_, uint8_t v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_){
_start:
{
switch(lean_ptr_tag(v_code_1352_))
{
case 0:
{
lean_object* v_decl_1360_; lean_object* v_k_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1374_; 
v_decl_1360_ = lean_ctor_get(v_code_1352_, 0);
v_k_1361_ = lean_ctor_get(v_code_1352_, 1);
v_isSharedCheck_1374_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1363_ = v_code_1352_;
v_isShared_1364_ = v_isSharedCheck_1374_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_k_1361_);
lean_inc(v_decl_1360_);
lean_dec(v_code_1352_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1374_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___y_1365_; uint8_t v___y_1366_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeLetDecl(v_pu_1351_, v_decl_1360_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
lean_object* v___y_1367_; uint8_t v___y_1368_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1361_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1367_ = _res.v0;
v___y_1368_ = _res.v1;
}
if (v___y_1368_ == 0)
{
lean_object* v___x_1370_; 
if (v_isShared_1364_ == 0)
{
lean_ctor_set(v___x_1363_, 1, v___y_1367_);
lean_ctor_set(v___x_1363_, 0, v___y_1365_);
v___x_1370_ = v___x_1363_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v___y_1365_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v___y_1367_);
v___x_1370_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
uint8_t v_tag_1371_; 
v_tag_1371_ = 0;
struct lean_results_1 _res = {v___x_1370_, v_tag_1371_};
return _res;
}
}
else
{
lean_dec(v___y_1365_);
lean_del_object(v___x_1363_);
struct lean_results_1 _res = {v___y_1367_, v___y_1368_};
return _res;
}
}
else
{
uint8_t v_tag_1373_; 
lean_del_object(v___x_1363_);
lean_dec_ref(v_k_1361_);
v_tag_1373_ = 1;
struct lean_results_1 _res = {v___y_1365_, v_tag_1373_};
return _res;
}
}
}
case 1:
{
lean_object* v_decl_1375_; lean_object* v_k_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1389_; 
v_decl_1375_ = lean_ctor_get(v_code_1352_, 0);
v_k_1376_ = lean_ctor_get(v_code_1352_, 1);
v_isSharedCheck_1389_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1378_ = v_code_1352_;
v_isShared_1379_ = v_isSharedCheck_1389_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_k_1376_);
lean_inc(v_decl_1375_);
lean_dec(v_code_1352_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1389_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___y_1380_; uint8_t v___y_1381_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeFunDecl(v_pu_1351_, v_decl_1375_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1380_ = _res.v0;
v___y_1381_ = _res.v1;
}
if (v___y_1381_ == 0)
{
lean_object* v___y_1382_; uint8_t v___y_1383_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1376_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
if (v___y_1383_ == 0)
{
lean_object* v___x_1385_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 1, v___y_1382_);
lean_ctor_set(v___x_1378_, 0, v___y_1380_);
v___x_1385_ = v___x_1378_;
goto v_reusejp_1384_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v___y_1380_);
lean_ctor_set(v_reuseFailAlloc_1387_, 1, v___y_1382_);
v___x_1385_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1384_;
}
v_reusejp_1384_:
{
uint8_t v_tag_1386_; 
v_tag_1386_ = 0;
struct lean_results_1 _res = {v___x_1385_, v_tag_1386_};
return _res;
}
}
else
{
lean_dec(v___y_1380_);
lean_del_object(v___x_1378_);
struct lean_results_1 _res = {v___y_1382_, v___y_1383_};
return _res;
}
}
else
{
uint8_t v_tag_1388_; 
lean_del_object(v___x_1378_);
lean_dec_ref(v_k_1376_);
v_tag_1388_ = 1;
struct lean_results_1 _res = {v___y_1380_, v_tag_1388_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_1390_; lean_object* v_k_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1404_; 
v_decl_1390_ = lean_ctor_get(v_code_1352_, 0);
v_k_1391_ = lean_ctor_get(v_code_1352_, 1);
v_isSharedCheck_1404_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1404_ == 0)
{
v___x_1393_ = v_code_1352_;
v_isShared_1394_ = v_isSharedCheck_1404_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_k_1391_);
lean_inc(v_decl_1390_);
lean_dec(v_code_1352_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1404_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___y_1395_; uint8_t v___y_1396_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeFunDecl(v_pu_1351_, v_decl_1390_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1395_ = _res.v0;
v___y_1396_ = _res.v1;
}
if (v___y_1396_ == 0)
{
lean_object* v___y_1397_; uint8_t v___y_1398_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1391_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1397_ = _res.v0;
v___y_1398_ = _res.v1;
}
if (v___y_1398_ == 0)
{
lean_object* v___x_1400_; 
if (v_isShared_1394_ == 0)
{
lean_ctor_set(v___x_1393_, 1, v___y_1397_);
lean_ctor_set(v___x_1393_, 0, v___y_1395_);
v___x_1400_ = v___x_1393_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v___y_1395_);
lean_ctor_set(v_reuseFailAlloc_1402_, 1, v___y_1397_);
v___x_1400_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
uint8_t v_tag_1401_; 
v_tag_1401_ = 0;
struct lean_results_1 _res = {v___x_1400_, v_tag_1401_};
return _res;
}
}
else
{
lean_dec(v___y_1395_);
lean_del_object(v___x_1393_);
struct lean_results_1 _res = {v___y_1397_, v___y_1398_};
return _res;
}
}
else
{
uint8_t v_tag_1403_; 
lean_del_object(v___x_1393_);
lean_dec_ref(v_k_1391_);
v_tag_1403_ = 1;
struct lean_results_1 _res = {v___y_1395_, v_tag_1403_};
return _res;
}
}
}
case 3:
{
lean_object* v_fvarId_1405_; lean_object* v_args_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1423_; 
v_fvarId_1405_ = lean_ctor_get(v_code_1352_, 0);
v_args_1406_ = lean_ctor_get(v_code_1352_, 1);
v_isSharedCheck_1423_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1423_ == 0)
{
v___x_1408_ = v_code_1352_;
v_isShared_1409_ = v_isSharedCheck_1423_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_args_1406_);
lean_inc(v_fvarId_1405_);
lean_dec(v_code_1352_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1423_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
uint8_t v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1410_ = 1;
v___x_1411_ = lean_st_ref_get(v_a_1354_);
v___x_1412_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1411_, v_fvarId_1405_, v___x_1410_);
lean_dec(v___x_1411_);
if (!lean_is_scalar(v___x_1412_))
{
lean_object* v_fvarId_1413_; lean_object* v___y_1414_; uint8_t v___y_1415_; 
v_fvarId_1413_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_fvarId_1413_);
lean_dec_ref_known(v___x_1412_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_1351_, v_args_1406_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1414_ = _res.v0;
v___y_1415_ = _res.v1;
}
if (v___y_1415_ == 0)
{
lean_object* v___x_1417_; 
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 1, v___y_1414_);
lean_ctor_set(v___x_1408_, 0, v_fvarId_1413_);
v___x_1417_ = v___x_1408_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v_fvarId_1413_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v___y_1414_);
v___x_1417_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
uint8_t v_tag_1418_; 
v_tag_1418_ = 0;
struct lean_results_1 _res = {v___x_1417_, v_tag_1418_};
return _res;
}
}
else
{
uint8_t v_tag_1420_; 
lean_dec(v_fvarId_1413_);
lean_del_object(v___x_1408_);
v_tag_1420_ = 1;
struct lean_results_1 _res = {v___y_1414_, v_tag_1420_};
return _res;
}
}
else
{
lean_del_object(v___x_1408_);
lean_dec_ref(v_args_1406_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
case 4:
{
lean_object* v_cases_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1457_; 
v_cases_1424_ = lean_ctor_get(v_code_1352_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1426_ = v_code_1352_;
v_isShared_1427_ = v_isSharedCheck_1457_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_cases_1424_);
lean_dec(v_code_1352_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1457_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v_typeName_1428_; lean_object* v_resultType_1429_; lean_object* v_discr_1430_; lean_object* v_alts_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1456_; 
v_typeName_1428_ = lean_ctor_get(v_cases_1424_, 0);
v_resultType_1429_ = lean_ctor_get(v_cases_1424_, 1);
v_discr_1430_ = lean_ctor_get(v_cases_1424_, 2);
v_alts_1431_ = lean_ctor_get(v_cases_1424_, 3);
v_isSharedCheck_1456_ = !lean_is_exclusive(v_cases_1424_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1433_ = v_cases_1424_;
v_isShared_1434_ = v_isSharedCheck_1456_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_alts_1431_);
lean_inc(v_discr_1430_);
lean_inc(v_resultType_1429_);
lean_inc(v_typeName_1428_);
lean_dec(v_cases_1424_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1456_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
uint8_t v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; 
v___x_1435_ = 1;
v___x_1436_ = lean_st_ref_get(v_a_1354_);
v___x_1437_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1436_, v_discr_1430_, v___x_1435_);
lean_dec(v___x_1436_);
if (!lean_is_scalar(v___x_1437_))
{
lean_object* v_fvarId_1438_; lean_object* v___y_1439_; uint8_t v___y_1440_; 
v_fvarId_1438_ = lean_ctor_get(v___x_1437_, 0);
lean_inc(v_fvarId_1438_);
lean_dec_ref_known(v___x_1437_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(v_pu_1351_, v_resultType_1429_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1439_ = _res.v0;
v___y_1440_ = _res.v1;
}
if (v___y_1440_ == 0)
{
size_t v_sz_1441_; size_t v___x_1442_; lean_object* v___y_1443_; uint8_t v___y_1444_; 
v_sz_1441_ = lean_array_size(v_alts_1431_);
v___x_1442_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeCode_spec__2(v_pu_1351_, v_sz_1441_, v___x_1442_, v_alts_1431_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1443_ = _res.v0;
v___y_1444_ = _res.v1;
}
if (v___y_1444_ == 0)
{
lean_object* v___x_1446_; 
if (v_isShared_1434_ == 0)
{
lean_ctor_set(v___x_1433_, 3, v___y_1443_);
lean_ctor_set(v___x_1433_, 2, v_fvarId_1438_);
lean_ctor_set(v___x_1433_, 1, v___y_1439_);
v___x_1446_ = v___x_1433_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_typeName_1428_);
lean_ctor_set(v_reuseFailAlloc_1451_, 1, v___y_1439_);
lean_ctor_set(v_reuseFailAlloc_1451_, 2, v_fvarId_1438_);
lean_ctor_set(v_reuseFailAlloc_1451_, 3, v___y_1443_);
v___x_1446_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
lean_object* v___x_1448_; 
if (v_isShared_1427_ == 0)
{
lean_ctor_set(v___x_1426_, 0, v___x_1446_);
v___x_1448_ = v___x_1426_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1450_; 
v_reuseFailAlloc_1450_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1450_, 0, v___x_1446_);
v___x_1448_ = v_reuseFailAlloc_1450_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
uint8_t v_tag_1449_; 
v_tag_1449_ = 0;
struct lean_results_1 _res = {v___x_1448_, v_tag_1449_};
return _res;
}
}
}
else
{
uint8_t v_tag_1452_; 
lean_dec(v___y_1439_);
lean_dec(v_fvarId_1438_);
lean_del_object(v___x_1433_);
lean_dec(v_typeName_1428_);
lean_del_object(v___x_1426_);
v_tag_1452_ = 1;
struct lean_results_1 _res = {v___y_1443_, v_tag_1452_};
return _res;
}
}
else
{
uint8_t v_tag_1453_; 
lean_dec(v_fvarId_1438_);
lean_del_object(v___x_1433_);
lean_dec_ref(v_alts_1431_);
lean_dec(v_typeName_1428_);
lean_del_object(v___x_1426_);
v_tag_1453_ = 1;
struct lean_results_1 _res = {v___y_1439_, v_tag_1453_};
return _res;
}
}
else
{
lean_del_object(v___x_1433_);
lean_dec_ref(v_alts_1431_);
lean_dec_ref(v_resultType_1429_);
lean_dec(v_typeName_1428_);
lean_del_object(v___x_1426_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
}
case 5:
{
lean_object* v_fvarId_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1472_; 
v_fvarId_1458_ = lean_ctor_get(v_code_1352_, 0);
v_isSharedCheck_1472_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1472_ == 0)
{
v___x_1460_ = v_code_1352_;
v_isShared_1461_ = v_isSharedCheck_1472_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_fvarId_1458_);
lean_dec(v_code_1352_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1472_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
uint8_t v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1462_ = 1;
v___x_1463_ = lean_st_ref_get(v_a_1354_);
v___x_1464_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1463_, v_fvarId_1458_, v___x_1462_);
lean_dec(v___x_1463_);
if (!lean_is_scalar(v___x_1464_))
{
lean_object* v_fvarId_1465_; lean_object* v___x_1467_; 
v_fvarId_1465_ = lean_ctor_get(v___x_1464_, 0);
lean_inc(v_fvarId_1465_);
lean_dec_ref_known(v___x_1464_, 1);
if (v_isShared_1461_ == 0)
{
lean_ctor_set(v___x_1460_, 0, v_fvarId_1465_);
v___x_1467_ = v___x_1460_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1469_; 
v_reuseFailAlloc_1469_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1469_, 0, v_fvarId_1465_);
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
lean_del_object(v___x_1460_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
case 6:
{
lean_object* v_type_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1484_; 
v_type_1473_ = lean_ctor_get(v_code_1352_, 0);
v_isSharedCheck_1484_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1475_ = v_code_1352_;
v_isShared_1476_ = v_isSharedCheck_1484_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_type_1473_);
lean_dec(v_code_1352_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1484_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v___y_1477_; uint8_t v___y_1478_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(v_pu_1351_, v_type_1473_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
lean_object* v___x_1480_; 
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 0, v___y_1477_);
v___x_1480_ = v___x_1475_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___y_1477_);
v___x_1480_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
uint8_t v_tag_1481_; 
v_tag_1481_ = 0;
struct lean_results_1 _res = {v___x_1480_, v_tag_1481_};
return _res;
}
}
else
{
uint8_t v_tag_1483_; 
lean_del_object(v___x_1475_);
v_tag_1483_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1483_};
return _res;
}
}
}
case 7:
{
lean_object* v_fvarId_1485_; lean_object* v_i_1486_; lean_object* v_y_1487_; lean_object* v_k_1488_; lean_object* v___x_1490_; uint8_t v_isShared_1491_; uint8_t v_isSharedCheck_1506_; 
v_fvarId_1485_ = lean_ctor_get(v_code_1352_, 0);
v_i_1486_ = lean_ctor_get(v_code_1352_, 1);
v_y_1487_ = lean_ctor_get(v_code_1352_, 2);
v_k_1488_ = lean_ctor_get(v_code_1352_, 3);
v_isSharedCheck_1506_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1490_ = v_code_1352_;
v_isShared_1491_ = v_isSharedCheck_1506_;
goto v_resetjp_1489_;
}
else
{
lean_inc(v_k_1488_);
lean_inc(v_y_1487_);
lean_inc(v_i_1486_);
lean_inc(v_fvarId_1485_);
lean_dec(v_code_1352_);
v___x_1490_ = lean_box(0);
v_isShared_1491_ = v_isSharedCheck_1506_;
goto v_resetjp_1489_;
}
v_resetjp_1489_:
{
uint8_t v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; 
v___x_1492_ = 1;
v___x_1493_ = lean_st_ref_get(v_a_1354_);
v___x_1494_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1493_, v_fvarId_1485_, v___x_1492_);
lean_dec(v___x_1493_);
if (!lean_is_scalar(v___x_1494_))
{
lean_object* v_fvarId_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___y_1498_; uint8_t v___y_1499_; 
v_fvarId_1495_ = lean_ctor_get(v___x_1494_, 0);
lean_inc(v_fvarId_1495_);
lean_dec_ref_known(v___x_1494_, 1);
v___x_1496_ = lean_st_ref_get(v_a_1354_);
v___x_1497_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_1351_, v___x_1496_, v_y_1487_, v___x_1492_);
lean_dec(v___x_1496_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1488_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1498_ = _res.v0;
v___y_1499_ = _res.v1;
}
if (v___y_1499_ == 0)
{
lean_object* v___x_1501_; 
if (v_isShared_1491_ == 0)
{
lean_ctor_set(v___x_1490_, 3, v___y_1498_);
lean_ctor_set(v___x_1490_, 2, v___x_1497_);
lean_ctor_set(v___x_1490_, 0, v_fvarId_1495_);
v___x_1501_ = v___x_1490_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v_fvarId_1495_);
lean_ctor_set(v_reuseFailAlloc_1503_, 1, v_i_1486_);
lean_ctor_set(v_reuseFailAlloc_1503_, 2, v___x_1497_);
lean_ctor_set(v_reuseFailAlloc_1503_, 3, v___y_1498_);
v___x_1501_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
uint8_t v_tag_1502_; 
v_tag_1502_ = 0;
struct lean_results_1 _res = {v___x_1501_, v_tag_1502_};
return _res;
}
}
else
{
lean_dec(v___x_1497_);
lean_dec(v_fvarId_1495_);
lean_del_object(v___x_1490_);
lean_dec(v_i_1486_);
struct lean_results_1 _res = {v___y_1498_, v___y_1499_};
return _res;
}
}
else
{
lean_del_object(v___x_1490_);
lean_dec_ref(v_k_1488_);
lean_dec(v_y_1487_);
lean_dec(v_i_1486_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
case 8:
{
lean_object* v_fvarId_1507_; lean_object* v_i_1508_; lean_object* v_y_1509_; lean_object* v_k_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1531_; 
v_fvarId_1507_ = lean_ctor_get(v_code_1352_, 0);
v_i_1508_ = lean_ctor_get(v_code_1352_, 1);
v_y_1509_ = lean_ctor_get(v_code_1352_, 2);
v_k_1510_ = lean_ctor_get(v_code_1352_, 3);
v_isSharedCheck_1531_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1531_ == 0)
{
v___x_1512_ = v_code_1352_;
v_isShared_1513_ = v_isSharedCheck_1531_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_k_1510_);
lean_inc(v_y_1509_);
lean_inc(v_i_1508_);
lean_inc(v_fvarId_1507_);
lean_dec(v_code_1352_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1531_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
uint8_t v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1514_ = 1;
v___x_1515_ = lean_st_ref_get(v_a_1354_);
v___x_1516_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1515_, v_fvarId_1507_, v___x_1514_);
lean_dec(v___x_1515_);
if (!lean_is_scalar(v___x_1516_))
{
lean_object* v_fvarId_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; 
v_fvarId_1517_ = lean_ctor_get(v___x_1516_, 0);
lean_inc(v_fvarId_1517_);
lean_dec_ref_known(v___x_1516_, 1);
v___x_1518_ = lean_st_ref_get(v_a_1354_);
v___x_1519_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1518_, v_y_1509_, v___x_1514_);
lean_dec(v___x_1518_);
if (!lean_is_scalar(v___x_1519_))
{
lean_object* v_fvarId_1520_; lean_object* v___y_1521_; uint8_t v___y_1522_; 
v_fvarId_1520_ = lean_ctor_get(v___x_1519_, 0);
lean_inc(v_fvarId_1520_);
lean_dec_ref_known(v___x_1519_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1510_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1521_ = _res.v0;
v___y_1522_ = _res.v1;
}
if (v___y_1522_ == 0)
{
lean_object* v___x_1524_; 
if (v_isShared_1513_ == 0)
{
lean_ctor_set(v___x_1512_, 3, v___y_1521_);
lean_ctor_set(v___x_1512_, 2, v_fvarId_1520_);
lean_ctor_set(v___x_1512_, 0, v_fvarId_1517_);
v___x_1524_ = v___x_1512_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v_fvarId_1517_);
lean_ctor_set(v_reuseFailAlloc_1526_, 1, v_i_1508_);
lean_ctor_set(v_reuseFailAlloc_1526_, 2, v_fvarId_1520_);
lean_ctor_set(v_reuseFailAlloc_1526_, 3, v___y_1521_);
v___x_1524_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
uint8_t v_tag_1525_; 
v_tag_1525_ = 0;
struct lean_results_1 _res = {v___x_1524_, v_tag_1525_};
return _res;
}
}
else
{
lean_dec(v_fvarId_1520_);
lean_dec(v_fvarId_1517_);
lean_del_object(v___x_1512_);
lean_dec(v_i_1508_);
struct lean_results_1 _res = {v___y_1521_, v___y_1522_};
return _res;
}
}
else
{
lean_dec(v_fvarId_1517_);
lean_del_object(v___x_1512_);
lean_dec_ref(v_k_1510_);
lean_dec(v_i_1508_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
else
{
lean_del_object(v___x_1512_);
lean_dec_ref(v_k_1510_);
lean_dec(v_y_1509_);
lean_dec(v_i_1508_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
case 9:
{
lean_object* v_fvarId_1532_; lean_object* v_i_1533_; lean_object* v_offset_1534_; lean_object* v_y_1535_; lean_object* v_ty_1536_; lean_object* v_k_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1561_; 
v_fvarId_1532_ = lean_ctor_get(v_code_1352_, 0);
v_i_1533_ = lean_ctor_get(v_code_1352_, 1);
v_offset_1534_ = lean_ctor_get(v_code_1352_, 2);
v_y_1535_ = lean_ctor_get(v_code_1352_, 3);
v_ty_1536_ = lean_ctor_get(v_code_1352_, 4);
v_k_1537_ = lean_ctor_get(v_code_1352_, 5);
v_isSharedCheck_1561_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1561_ == 0)
{
v___x_1539_ = v_code_1352_;
v_isShared_1540_ = v_isSharedCheck_1561_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_k_1537_);
lean_inc(v_ty_1536_);
lean_inc(v_y_1535_);
lean_inc(v_offset_1534_);
lean_inc(v_i_1533_);
lean_inc(v_fvarId_1532_);
lean_dec(v_code_1352_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1561_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
uint8_t v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; 
v___x_1541_ = 1;
v___x_1542_ = lean_st_ref_get(v_a_1354_);
v___x_1543_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1542_, v_fvarId_1532_, v___x_1541_);
lean_dec(v___x_1542_);
if (!lean_is_scalar(v___x_1543_))
{
lean_object* v_fvarId_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; 
v_fvarId_1544_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_fvarId_1544_);
lean_dec_ref_known(v___x_1543_, 1);
v___x_1545_ = lean_st_ref_get(v_a_1354_);
v___x_1546_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1545_, v_y_1535_, v___x_1541_);
lean_dec(v___x_1545_);
if (!lean_is_scalar(v___x_1546_))
{
lean_object* v_fvarId_1547_; lean_object* v___y_1548_; uint8_t v___y_1549_; 
v_fvarId_1547_ = lean_ctor_get(v___x_1546_, 0);
lean_inc(v_fvarId_1547_);
lean_dec_ref_known(v___x_1546_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(v_pu_1351_, v_ty_1536_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1548_ = _res.v0;
v___y_1549_ = _res.v1;
}
if (v___y_1549_ == 0)
{
lean_object* v___y_1550_; uint8_t v___y_1551_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1537_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
if (v___y_1551_ == 0)
{
lean_object* v___x_1553_; 
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 5, v___y_1550_);
lean_ctor_set(v___x_1539_, 4, v___y_1548_);
lean_ctor_set(v___x_1539_, 3, v_fvarId_1547_);
lean_ctor_set(v___x_1539_, 0, v_fvarId_1544_);
v___x_1553_ = v___x_1539_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_fvarId_1544_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_i_1533_);
lean_ctor_set(v_reuseFailAlloc_1555_, 2, v_offset_1534_);
lean_ctor_set(v_reuseFailAlloc_1555_, 3, v_fvarId_1547_);
lean_ctor_set(v_reuseFailAlloc_1555_, 4, v___y_1548_);
lean_ctor_set(v_reuseFailAlloc_1555_, 5, v___y_1550_);
v___x_1553_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
uint8_t v_tag_1554_; 
v_tag_1554_ = 0;
struct lean_results_1 _res = {v___x_1553_, v_tag_1554_};
return _res;
}
}
else
{
lean_dec(v___y_1548_);
lean_dec(v_fvarId_1547_);
lean_dec(v_fvarId_1544_);
lean_del_object(v___x_1539_);
lean_dec(v_offset_1534_);
lean_dec(v_i_1533_);
struct lean_results_1 _res = {v___y_1550_, v___y_1551_};
return _res;
}
}
else
{
uint8_t v_tag_1556_; 
lean_dec(v_fvarId_1547_);
lean_dec(v_fvarId_1544_);
lean_del_object(v___x_1539_);
lean_dec_ref(v_k_1537_);
lean_dec(v_offset_1534_);
lean_dec(v_i_1533_);
v_tag_1556_ = 1;
struct lean_results_1 _res = {v___y_1548_, v_tag_1556_};
return _res;
}
}
else
{
lean_dec(v_fvarId_1544_);
lean_del_object(v___x_1539_);
lean_dec_ref(v_k_1537_);
lean_dec_ref(v_ty_1536_);
lean_dec(v_offset_1534_);
lean_dec(v_i_1533_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
else
{
lean_del_object(v___x_1539_);
lean_dec_ref(v_k_1537_);
lean_dec_ref(v_ty_1536_);
lean_dec(v_y_1535_);
lean_dec(v_offset_1534_);
lean_dec(v_i_1533_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
case 10:
{
lean_object* v_fvarId_1562_; lean_object* v_cidx_1563_; lean_object* v_k_1564_; lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1580_; 
v_fvarId_1562_ = lean_ctor_get(v_code_1352_, 0);
v_cidx_1563_ = lean_ctor_get(v_code_1352_, 1);
v_k_1564_ = lean_ctor_get(v_code_1352_, 2);
v_isSharedCheck_1580_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1566_ = v_code_1352_;
v_isShared_1567_ = v_isSharedCheck_1580_;
goto v_resetjp_1565_;
}
else
{
lean_inc(v_k_1564_);
lean_inc(v_cidx_1563_);
lean_inc(v_fvarId_1562_);
lean_dec(v_code_1352_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1580_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
uint8_t v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; 
v___x_1568_ = 1;
v___x_1569_ = lean_st_ref_get(v_a_1354_);
v___x_1570_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1569_, v_fvarId_1562_, v___x_1568_);
lean_dec(v___x_1569_);
if (!lean_is_scalar(v___x_1570_))
{
lean_object* v_fvarId_1571_; lean_object* v___y_1572_; uint8_t v___y_1573_; 
v_fvarId_1571_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_fvarId_1571_);
lean_dec_ref_known(v___x_1570_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1564_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1572_ = _res.v0;
v___y_1573_ = _res.v1;
}
if (v___y_1573_ == 0)
{
lean_object* v___x_1575_; 
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 2, v___y_1572_);
lean_ctor_set(v___x_1566_, 0, v_fvarId_1571_);
v___x_1575_ = v___x_1566_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v_fvarId_1571_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_cidx_1563_);
lean_ctor_set(v_reuseFailAlloc_1577_, 2, v___y_1572_);
v___x_1575_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
uint8_t v_tag_1576_; 
v_tag_1576_ = 0;
struct lean_results_1 _res = {v___x_1575_, v_tag_1576_};
return _res;
}
}
else
{
lean_dec(v_fvarId_1571_);
lean_del_object(v___x_1566_);
lean_dec(v_cidx_1563_);
struct lean_results_1 _res = {v___y_1572_, v___y_1573_};
return _res;
}
}
else
{
lean_del_object(v___x_1566_);
lean_dec_ref(v_k_1564_);
lean_dec(v_cidx_1563_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
case 11:
{
lean_object* v_fvarId_1581_; lean_object* v_n_1582_; uint8_t v_check_1583_; uint8_t v_persistent_1584_; lean_object* v_k_1585_; lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1601_; 
v_fvarId_1581_ = lean_ctor_get(v_code_1352_, 0);
v_n_1582_ = lean_ctor_get(v_code_1352_, 1);
v_check_1583_ = lean_ctor_get_uint8(v_code_1352_, sizeof(void*)*3);
v_persistent_1584_ = lean_ctor_get_uint8(v_code_1352_, sizeof(void*)*3 + 1);
v_k_1585_ = lean_ctor_get(v_code_1352_, 2);
v_isSharedCheck_1601_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1587_ = v_code_1352_;
v_isShared_1588_ = v_isSharedCheck_1601_;
goto v_resetjp_1586_;
}
else
{
lean_inc(v_k_1585_);
lean_inc(v_n_1582_);
lean_inc(v_fvarId_1581_);
lean_dec(v_code_1352_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1601_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
uint8_t v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1589_ = 1;
v___x_1590_ = lean_st_ref_get(v_a_1354_);
v___x_1591_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1590_, v_fvarId_1581_, v___x_1589_);
lean_dec(v___x_1590_);
if (!lean_is_scalar(v___x_1591_))
{
lean_object* v_fvarId_1592_; lean_object* v___y_1593_; uint8_t v___y_1594_; 
v_fvarId_1592_ = lean_ctor_get(v___x_1591_, 0);
lean_inc(v_fvarId_1592_);
lean_dec_ref_known(v___x_1591_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1585_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1593_ = _res.v0;
v___y_1594_ = _res.v1;
}
if (v___y_1594_ == 0)
{
lean_object* v___x_1596_; 
if (v_isShared_1588_ == 0)
{
lean_ctor_set(v___x_1587_, 2, v___y_1593_);
lean_ctor_set(v___x_1587_, 0, v_fvarId_1592_);
v___x_1596_ = v___x_1587_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v_fvarId_1592_);
lean_ctor_set(v_reuseFailAlloc_1598_, 1, v_n_1582_);
lean_ctor_set(v_reuseFailAlloc_1598_, 2, v___y_1593_);
lean_ctor_set_uint8(v_reuseFailAlloc_1598_, sizeof(void*)*3, v_check_1583_);
lean_ctor_set_uint8(v_reuseFailAlloc_1598_, sizeof(void*)*3 + 1, v_persistent_1584_);
v___x_1596_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
uint8_t v_tag_1597_; 
v_tag_1597_ = 0;
struct lean_results_1 _res = {v___x_1596_, v_tag_1597_};
return _res;
}
}
else
{
lean_dec(v_fvarId_1592_);
lean_del_object(v___x_1587_);
lean_dec(v_n_1582_);
struct lean_results_1 _res = {v___y_1593_, v___y_1594_};
return _res;
}
}
else
{
lean_del_object(v___x_1587_);
lean_dec_ref(v_k_1585_);
lean_dec(v_n_1582_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
case 12:
{
lean_object* v_fvarId_1602_; lean_object* v_n_1603_; uint8_t v_check_1604_; uint8_t v_persistent_1605_; lean_object* v_objs_x3f_1606_; lean_object* v_k_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1623_; 
v_fvarId_1602_ = lean_ctor_get(v_code_1352_, 0);
v_n_1603_ = lean_ctor_get(v_code_1352_, 1);
v_check_1604_ = lean_ctor_get_uint8(v_code_1352_, sizeof(void*)*4);
v_persistent_1605_ = lean_ctor_get_uint8(v_code_1352_, sizeof(void*)*4 + 1);
v_objs_x3f_1606_ = lean_ctor_get(v_code_1352_, 2);
v_k_1607_ = lean_ctor_get(v_code_1352_, 3);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1623_ == 0)
{
v___x_1609_ = v_code_1352_;
v_isShared_1610_ = v_isSharedCheck_1623_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_k_1607_);
lean_inc(v_objs_x3f_1606_);
lean_inc(v_n_1603_);
lean_inc(v_fvarId_1602_);
lean_dec(v_code_1352_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1623_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
uint8_t v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; 
v___x_1611_ = 1;
v___x_1612_ = lean_st_ref_get(v_a_1354_);
v___x_1613_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1612_, v_fvarId_1602_, v___x_1611_);
lean_dec(v___x_1612_);
if (!lean_is_scalar(v___x_1613_))
{
lean_object* v_fvarId_1614_; lean_object* v___y_1615_; uint8_t v___y_1616_; 
v_fvarId_1614_ = lean_ctor_get(v___x_1613_, 0);
lean_inc(v_fvarId_1614_);
lean_dec_ref_known(v___x_1613_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1607_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1615_ = _res.v0;
v___y_1616_ = _res.v1;
}
if (v___y_1616_ == 0)
{
lean_object* v___x_1618_; 
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 3, v___y_1615_);
lean_ctor_set(v___x_1609_, 0, v_fvarId_1614_);
v___x_1618_ = v___x_1609_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v_fvarId_1614_);
lean_ctor_set(v_reuseFailAlloc_1620_, 1, v_n_1603_);
lean_ctor_set(v_reuseFailAlloc_1620_, 2, v_objs_x3f_1606_);
lean_ctor_set(v_reuseFailAlloc_1620_, 3, v___y_1615_);
lean_ctor_set_uint8(v_reuseFailAlloc_1620_, sizeof(void*)*4, v_check_1604_);
lean_ctor_set_uint8(v_reuseFailAlloc_1620_, sizeof(void*)*4 + 1, v_persistent_1605_);
v___x_1618_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
uint8_t v_tag_1619_; 
v_tag_1619_ = 0;
struct lean_results_1 _res = {v___x_1618_, v_tag_1619_};
return _res;
}
}
else
{
lean_dec(v_fvarId_1614_);
lean_del_object(v___x_1609_);
lean_dec(v_objs_x3f_1606_);
lean_dec(v_n_1603_);
struct lean_results_1 _res = {v___y_1615_, v___y_1616_};
return _res;
}
}
else
{
lean_del_object(v___x_1609_);
lean_dec_ref(v_k_1607_);
lean_dec(v_objs_x3f_1606_);
lean_dec(v_n_1603_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
case 13:
{
lean_object* v_fvarId_1624_; lean_object* v_k_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1641_; 
v_fvarId_1624_ = lean_ctor_get(v_code_1352_, 0);
v_k_1625_ = lean_ctor_get(v_code_1352_, 1);
v_isSharedCheck_1641_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1641_ == 0)
{
v___x_1627_ = v_code_1352_;
v_isShared_1628_ = v_isSharedCheck_1641_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_k_1625_);
lean_inc(v_fvarId_1624_);
lean_dec(v_code_1352_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1641_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
uint8_t v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1629_ = 1;
v___x_1630_ = lean_st_ref_get(v_a_1354_);
v___x_1631_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1630_, v_fvarId_1624_, v___x_1629_);
lean_dec(v___x_1630_);
if (!lean_is_scalar(v___x_1631_))
{
lean_object* v_fvarId_1632_; lean_object* v___y_1633_; uint8_t v___y_1634_; 
v_fvarId_1632_ = lean_ctor_get(v___x_1631_, 0);
lean_inc(v_fvarId_1632_);
lean_dec_ref_known(v___x_1631_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1625_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1633_ = _res.v0;
v___y_1634_ = _res.v1;
}
if (v___y_1634_ == 0)
{
lean_object* v___x_1636_; 
if (v_isShared_1628_ == 0)
{
lean_ctor_set(v___x_1627_, 1, v___y_1633_);
lean_ctor_set(v___x_1627_, 0, v_fvarId_1632_);
v___x_1636_ = v___x_1627_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v_fvarId_1632_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v___y_1633_);
v___x_1636_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
uint8_t v_tag_1637_; 
v_tag_1637_ = 0;
struct lean_results_1 _res = {v___x_1636_, v_tag_1637_};
return _res;
}
}
else
{
lean_dec(v_fvarId_1632_);
lean_del_object(v___x_1627_);
struct lean_results_1 _res = {v___y_1633_, v___y_1634_};
return _res;
}
}
else
{
lean_del_object(v___x_1627_);
lean_dec_ref(v_k_1625_);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_1351_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
}
}
}
case 14:
{
lean_object* v_results_1642_; lean_object* v_fn_1643_; lean_object* v_args_1644_; lean_object* v_k_1645_; lean_object* v___x_1647_; uint8_t v_isShared_1648_; uint8_t v_isSharedCheck_1663_; 
v_results_1642_ = lean_ctor_get(v_code_1352_, 0);
v_fn_1643_ = lean_ctor_get(v_code_1352_, 1);
v_args_1644_ = lean_ctor_get(v_code_1352_, 2);
v_k_1645_ = lean_ctor_get(v_code_1352_, 3);
v_isSharedCheck_1663_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1647_ = v_code_1352_;
v_isShared_1648_ = v_isSharedCheck_1663_;
goto v_resetjp_1646_;
}
else
{
lean_inc(v_k_1645_);
lean_inc(v_args_1644_);
lean_inc(v_fn_1643_);
lean_inc(v_results_1642_);
lean_dec(v_code_1352_);
v___x_1647_ = lean_box(0);
v_isShared_1648_ = v_isSharedCheck_1663_;
goto v_resetjp_1646_;
}
v_resetjp_1646_:
{
lean_object* v___y_1649_; uint8_t v___y_1650_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_1351_, v_args_1644_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1649_ = _res.v0;
v___y_1650_ = _res.v1;
}
if (v___y_1650_ == 0)
{
size_t v_sz_1651_; size_t v___x_1652_; lean_object* v___y_1653_; uint8_t v___y_1654_; 
v_sz_1651_ = lean_array_size(v_results_1642_);
v___x_1652_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0(v_pu_1351_, v_sz_1651_, v___x_1652_, v_results_1642_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1653_ = _res.v0;
v___y_1654_ = _res.v1;
}
if (v___y_1654_ == 0)
{
lean_object* v___y_1655_; uint8_t v___y_1656_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1351_, v_k_1645_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1655_ = _res.v0;
v___y_1656_ = _res.v1;
}
if (v___y_1656_ == 0)
{
lean_object* v___x_1658_; 
if (v_isShared_1648_ == 0)
{
lean_ctor_set(v___x_1647_, 3, v___y_1655_);
lean_ctor_set(v___x_1647_, 2, v___y_1649_);
lean_ctor_set(v___x_1647_, 0, v___y_1653_);
v___x_1658_ = v___x_1647_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v___y_1653_);
lean_ctor_set(v_reuseFailAlloc_1660_, 1, v_fn_1643_);
lean_ctor_set(v_reuseFailAlloc_1660_, 2, v___y_1649_);
lean_ctor_set(v_reuseFailAlloc_1660_, 3, v___y_1655_);
v___x_1658_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
uint8_t v_tag_1659_; 
v_tag_1659_ = 0;
struct lean_results_1 _res = {v___x_1658_, v_tag_1659_};
return _res;
}
}
else
{
lean_dec(v___y_1653_);
lean_dec(v___y_1649_);
lean_del_object(v___x_1647_);
lean_dec(v_fn_1643_);
struct lean_results_1 _res = {v___y_1655_, v___y_1656_};
return _res;
}
}
else
{
uint8_t v_tag_1661_; 
lean_dec(v___y_1649_);
lean_del_object(v___x_1647_);
lean_dec_ref(v_k_1645_);
lean_dec(v_fn_1643_);
v_tag_1661_ = 1;
struct lean_results_1 _res = {v___y_1653_, v_tag_1661_};
return _res;
}
}
else
{
uint8_t v_tag_1662_; 
lean_del_object(v___x_1647_);
lean_dec_ref(v_k_1645_);
lean_dec(v_fn_1643_);
lean_dec_ref(v_results_1642_);
v_tag_1662_ = 1;
struct lean_results_1 _res = {v___y_1649_, v_tag_1662_};
return _res;
}
}
}
case 15:
{
lean_object* v_args_1664_; lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1675_; 
v_args_1664_ = lean_ctor_get(v_code_1352_, 0);
v_isSharedCheck_1675_ = !lean_is_exclusive(v_code_1352_);
if (v_isSharedCheck_1675_ == 0)
{
v___x_1666_ = v_code_1352_;
v_isShared_1667_ = v_isSharedCheck_1675_;
goto v_resetjp_1665_;
}
else
{
lean_inc(v_args_1664_);
lean_dec(v_code_1352_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1675_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
lean_object* v___y_1668_; uint8_t v___y_1669_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_1351_, v_args_1664_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1668_ = _res.v0;
v___y_1669_ = _res.v1;
}
if (v___y_1669_ == 0)
{
lean_object* v___x_1671_; 
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 0, v___y_1668_);
v___x_1671_ = v___x_1666_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v___y_1668_);
v___x_1671_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
uint8_t v_tag_1672_; 
v_tag_1672_ = 0;
struct lean_results_1 _res = {v___x_1671_, v_tag_1672_};
return _res;
}
}
else
{
uint8_t v_tag_1674_; 
lean_del_object(v___x_1666_);
v_tag_1674_ = 1;
struct lean_results_1 _res = {v___y_1668_, v_tag_1674_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeFunDecl(uint8_t v_pu_1676_, lean_object* v_decl_1677_, uint8_t v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_){
_start:
{
lean_object* v_fvarId_1685_; lean_object* v_binderName_1686_; lean_object* v_params_1687_; lean_object* v_type_1688_; lean_object* v_value_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1726_; 
v_fvarId_1685_ = lean_ctor_get(v_decl_1677_, 0);
v_binderName_1686_ = lean_ctor_get(v_decl_1677_, 1);
v_params_1687_ = lean_ctor_get(v_decl_1677_, 2);
v_type_1688_ = lean_ctor_get(v_decl_1677_, 3);
v_value_1689_ = lean_ctor_get(v_decl_1677_, 4);
v_isSharedCheck_1726_ = !lean_is_exclusive(v_decl_1677_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1691_ = v_decl_1677_;
v_isShared_1692_ = v_isSharedCheck_1726_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_value_1689_);
lean_inc(v_type_1688_);
lean_inc(v_params_1687_);
lean_inc(v_binderName_1686_);
lean_inc(v_fvarId_1685_);
lean_dec(v_decl_1677_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1726_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v___y_1693_; uint8_t v___y_1694_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(v_pu_1676_, v_type_1688_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
v___y_1693_ = _res.v0;
v___y_1694_ = _res.v1;
}
if (v___y_1694_ == 0)
{
lean_object* v___y_1695_; uint8_t v___y_1696_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_refreshBinderName___redArg(v_binderName_1686_, v_a_1678_, v_a_1681_);
v___y_1695_ = _res.v0;
v___y_1696_ = _res.v1;
}
if (v___y_1696_ == 0)
{
size_t v_sz_1697_; size_t v___x_1698_; lean_object* v___y_1699_; uint8_t v___y_1700_; 
v_sz_1697_ = lean_array_size(v_params_1687_);
v___x_1698_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0(v_pu_1676_, v_sz_1697_, v___x_1698_, v_params_1687_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
v___y_1699_ = _res.v0;
v___y_1700_ = _res.v1;
}
if (v___y_1700_ == 0)
{
lean_object* v___y_1701_; uint8_t v___y_1702_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_1676_, v_value_1689_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
v___y_1701_ = _res.v0;
v___y_1702_ = _res.v1;
}
if (v___y_1702_ == 0)
{
lean_object* v___y_1703_; uint8_t v___y_1704_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_mkNewFVarId___redArg(v_fvarId_1685_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_);
v___y_1703_ = _res.v0;
v___y_1704_ = _res.v1;
}
if (v___y_1704_ == 0)
{
lean_object* v___x_1706_; 
if (v_isShared_1692_ == 0)
{
lean_ctor_set(v___x_1691_, 4, v___y_1701_);
lean_ctor_set(v___x_1691_, 3, v___y_1693_);
lean_ctor_set(v___x_1691_, 2, v___y_1699_);
lean_ctor_set(v___x_1691_, 1, v___y_1695_);
lean_ctor_set(v___x_1691_, 0, v___y_1703_);
v___x_1706_ = v___x_1691_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v___y_1703_);
lean_ctor_set(v_reuseFailAlloc_1720_, 1, v___y_1695_);
lean_ctor_set(v_reuseFailAlloc_1720_, 2, v___y_1699_);
lean_ctor_set(v_reuseFailAlloc_1720_, 3, v___y_1693_);
lean_ctor_set(v_reuseFailAlloc_1720_, 4, v___y_1701_);
v___x_1706_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
lean_object* v___x_1707_; lean_object* v_lctx_1708_; lean_object* v_nextIdx_1709_; lean_object* v___x_1711_; uint8_t v_isShared_1712_; uint8_t v_isSharedCheck_1719_; 
v___x_1707_ = lean_st_ref_take(v_a_1681_);
v_lctx_1708_ = lean_ctor_get(v___x_1707_, 0);
v_nextIdx_1709_ = lean_ctor_get(v___x_1707_, 1);
v_isSharedCheck_1719_ = !lean_is_exclusive(v___x_1707_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1711_ = v___x_1707_;
v_isShared_1712_ = v_isSharedCheck_1719_;
goto v_resetjp_1710_;
}
else
{
lean_inc(v_nextIdx_1709_);
lean_inc(v_lctx_1708_);
lean_dec(v___x_1707_);
v___x_1711_ = lean_box(0);
v_isShared_1712_ = v_isSharedCheck_1719_;
goto v_resetjp_1710_;
}
v_resetjp_1710_:
{
lean_object* v___x_1713_; lean_object* v___x_1715_; 
lean_inc_ref(v___x_1706_);
v___x_1713_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v_pu_1676_, v_lctx_1708_, v___x_1706_);
if (v_isShared_1712_ == 0)
{
lean_ctor_set(v___x_1711_, 0, v___x_1713_);
v___x_1715_ = v___x_1711_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1718_; 
v_reuseFailAlloc_1718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1718_, 0, v___x_1713_);
lean_ctor_set(v_reuseFailAlloc_1718_, 1, v_nextIdx_1709_);
v___x_1715_ = v_reuseFailAlloc_1718_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
lean_object* v___x_1716_; uint8_t v_tag_1717_; 
v___x_1716_ = lean_st_ref_put(v_a_1681_, v___x_1715_);
v_tag_1717_ = 0;
struct lean_results_1 _res = {v___x_1706_, v_tag_1717_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1721_; 
lean_dec(v___y_1701_);
lean_dec(v___y_1699_);
lean_dec(v___y_1695_);
lean_dec(v___y_1693_);
lean_del_object(v___x_1691_);
v_tag_1721_ = 1;
struct lean_results_1 _res = {v___y_1703_, v_tag_1721_};
return _res;
}
}
else
{
uint8_t v_tag_1722_; 
lean_dec(v___y_1699_);
lean_dec(v___y_1695_);
lean_dec(v___y_1693_);
lean_del_object(v___x_1691_);
lean_dec(v_fvarId_1685_);
v_tag_1722_ = 1;
struct lean_results_1 _res = {v___y_1701_, v_tag_1722_};
return _res;
}
}
else
{
uint8_t v_tag_1723_; 
lean_dec(v___y_1695_);
lean_dec(v___y_1693_);
lean_del_object(v___x_1691_);
lean_dec_ref(v_value_1689_);
lean_dec(v_fvarId_1685_);
v_tag_1723_ = 1;
struct lean_results_1 _res = {v___y_1699_, v_tag_1723_};
return _res;
}
}
else
{
uint8_t v_tag_1724_; 
lean_dec(v___y_1693_);
lean_del_object(v___x_1691_);
lean_dec_ref(v_value_1689_);
lean_dec_ref(v_params_1687_);
lean_dec(v_fvarId_1685_);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v___y_1695_, v_tag_1724_};
return _res;
}
}
else
{
uint8_t v_tag_1725_; 
lean_del_object(v___x_1691_);
lean_dec_ref(v_value_1689_);
lean_dec_ref(v_params_1687_);
lean_dec(v_binderName_1686_);
lean_dec(v_fvarId_1685_);
v_tag_1725_ = 1;
struct lean_results_1 _res = {v___y_1693_, v_tag_1725_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeFunDecl___boxed(lean_object* v_pu_1727_, lean_object* v_decl_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_){
_start:
{
uint8_t v_pu_boxed_1736_; uint8_t v_a_boxed_1737_; lean_object* v_res_1738_; 
v_pu_boxed_1736_ = lean_unbox(v_pu_1727_);
v_a_boxed_1737_ = lean_unbox(v_a_1729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeFunDecl(v_pu_boxed_1736_, v_decl_1728_, v_a_boxed_1737_, v_a_1730_, v_a_1731_, v_a_1732_, v_a_1733_, v_a_1734_);
v_res_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1738_, 0, _res.v0);
}
lean_dec(v_a_1734_);
lean_dec_ref(v_a_1733_);
lean_dec(v_a_1732_);
lean_dec_ref(v_a_1731_);
lean_dec(v_a_1730_);
return v_res_1738_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeCode_spec__2___boxed(lean_object* v_pu_1739_, lean_object* v_sz_1740_, lean_object* v_i_1741_, lean_object* v_bs_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
uint8_t v_pu_boxed_1750_; size_t v_sz_boxed_1751_; size_t v_i_boxed_1752_; uint8_t v___y_23286__boxed_1753_; lean_object* v_res_1754_; 
v_pu_boxed_1750_ = lean_unbox(v_pu_1739_);
v_sz_boxed_1751_ = lean_unbox_usize(v_sz_1740_);
lean_dec(v_sz_1740_);
v_i_boxed_1752_ = lean_unbox_usize(v_i_1741_);
lean_dec(v_i_1741_);
v___y_23286__boxed_1753_ = lean_unbox(v___y_1743_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeCode_spec__2(v_pu_boxed_1750_, v_sz_boxed_1751_, v_i_boxed_1752_, v_bs_1742_, v___y_23286__boxed_1753_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_);
v_res_1754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1754_, 0, _res.v0);
}
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec(v___y_1744_);
return v_res_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCode___boxed(lean_object* v_pu_1755_, lean_object* v_code_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_){
_start:
{
uint8_t v_pu_boxed_1764_; uint8_t v_a_boxed_1765_; lean_object* v_res_1766_; 
v_pu_boxed_1764_ = lean_unbox(v_pu_1755_);
v_a_boxed_1765_ = lean_unbox(v_a_1757_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_boxed_1764_, v_code_1756_, v_a_boxed_1765_, v_a_1758_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_);
v_res_1766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1766_, 0, _res.v0);
}
lean_dec(v_a_1762_);
lean_dec_ref(v_a_1761_);
lean_dec(v_a_1760_);
lean_dec_ref(v_a_1759_);
lean_dec(v_a_1758_);
return v_res_1766_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1767_; 
v___x_1767_ = l_Lean_Compiler_LCNF_instInhabitedCodeDecl_default___redArg();
return v___x_1767_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(lean_object* v_msg_1768_, uint8_t v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_){
_start:
{
lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v_toApplicative_1778_; lean_object* v___x_1780_; uint8_t v_isShared_1781_; uint8_t v_isSharedCheck_1842_; 
v___x_1776_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__0);
v___x_1777_ = l_StateRefT_x27_instMonad___redArg(v___x_1776_);
v_toApplicative_1778_ = lean_ctor_get(v___x_1777_, 0);
v_isSharedCheck_1842_ = !lean_is_exclusive(v___x_1777_);
if (v_isSharedCheck_1842_ == 0)
{
lean_object* v_unused_1843_; 
v_unused_1843_ = lean_ctor_get(v___x_1777_, 1);
lean_dec(v_unused_1843_);
v___x_1780_ = v___x_1777_;
v_isShared_1781_ = v_isSharedCheck_1842_;
goto v_resetjp_1779_;
}
else
{
lean_inc(v_toApplicative_1778_);
lean_dec(v___x_1777_);
v___x_1780_ = lean_box(0);
v_isShared_1781_ = v_isSharedCheck_1842_;
goto v_resetjp_1779_;
}
v_resetjp_1779_:
{
lean_object* v_toFunctor_1782_; lean_object* v_toSeq_1783_; lean_object* v_toSeqLeft_1784_; lean_object* v_toSeqRight_1785_; lean_object* v___x_1787_; uint8_t v_isShared_1788_; uint8_t v_isSharedCheck_1840_; 
v_toFunctor_1782_ = lean_ctor_get(v_toApplicative_1778_, 0);
v_toSeq_1783_ = lean_ctor_get(v_toApplicative_1778_, 2);
v_toSeqLeft_1784_ = lean_ctor_get(v_toApplicative_1778_, 3);
v_toSeqRight_1785_ = lean_ctor_get(v_toApplicative_1778_, 4);
v_isSharedCheck_1840_ = !lean_is_exclusive(v_toApplicative_1778_);
if (v_isSharedCheck_1840_ == 0)
{
lean_object* v_unused_1841_; 
v_unused_1841_ = lean_ctor_get(v_toApplicative_1778_, 1);
lean_dec(v_unused_1841_);
v___x_1787_ = v_toApplicative_1778_;
v_isShared_1788_ = v_isSharedCheck_1840_;
goto v_resetjp_1786_;
}
else
{
lean_inc(v_toSeqRight_1785_);
lean_inc(v_toSeqLeft_1784_);
lean_inc(v_toSeq_1783_);
lean_inc(v_toFunctor_1782_);
lean_dec(v_toApplicative_1778_);
v___x_1787_ = lean_box(0);
v_isShared_1788_ = v_isSharedCheck_1840_;
goto v_resetjp_1786_;
}
v_resetjp_1786_:
{
lean_object* v___f_1789_; lean_object* v___f_1790_; lean_object* v___f_1791_; lean_object* v___f_1792_; lean_object* v___x_1793_; lean_object* v___f_1794_; lean_object* v___f_1795_; lean_object* v___f_1796_; lean_object* v___x_1798_; 
v___f_1789_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__1));
v___f_1790_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__2));
lean_inc_ref(v_toFunctor_1782_);
v___f_1791_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1791_, 0, v_toFunctor_1782_);
v___f_1792_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1792_, 0, v_toFunctor_1782_);
v___x_1793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1793_, 0, v___f_1791_);
lean_ctor_set(v___x_1793_, 1, v___f_1792_);
v___f_1794_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1794_, 0, v_toSeqRight_1785_);
v___f_1795_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1795_, 0, v_toSeqLeft_1784_);
v___f_1796_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1796_, 0, v_toSeq_1783_);
if (v_isShared_1788_ == 0)
{
lean_ctor_set(v___x_1787_, 4, v___f_1794_);
lean_ctor_set(v___x_1787_, 3, v___f_1795_);
lean_ctor_set(v___x_1787_, 2, v___f_1796_);
lean_ctor_set(v___x_1787_, 1, v___f_1789_);
lean_ctor_set(v___x_1787_, 0, v___x_1793_);
v___x_1798_ = v___x_1787_;
goto v_reusejp_1797_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v___x_1793_);
lean_ctor_set(v_reuseFailAlloc_1839_, 1, v___f_1789_);
lean_ctor_set(v_reuseFailAlloc_1839_, 2, v___f_1796_);
lean_ctor_set(v_reuseFailAlloc_1839_, 3, v___f_1795_);
lean_ctor_set(v_reuseFailAlloc_1839_, 4, v___f_1794_);
v___x_1798_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1797_;
}
v_reusejp_1797_:
{
lean_object* v___x_1800_; 
if (v_isShared_1781_ == 0)
{
lean_ctor_set(v___x_1780_, 1, v___f_1790_);
lean_ctor_set(v___x_1780_, 0, v___x_1798_);
v___x_1800_ = v___x_1780_;
goto v_reusejp_1799_;
}
else
{
lean_object* v_reuseFailAlloc_1838_; 
v_reuseFailAlloc_1838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1838_, 0, v___x_1798_);
lean_ctor_set(v_reuseFailAlloc_1838_, 1, v___f_1790_);
v___x_1800_ = v_reuseFailAlloc_1838_;
goto v_reusejp_1799_;
}
v_reusejp_1799_:
{
lean_object* v___x_1801_; lean_object* v_toApplicative_1802_; lean_object* v___x_1804_; uint8_t v_isShared_1805_; uint8_t v_isSharedCheck_1836_; 
v___x_1801_ = l_StateRefT_x27_instMonad___redArg(v___x_1800_);
v_toApplicative_1802_ = lean_ctor_get(v___x_1801_, 0);
v_isSharedCheck_1836_ = !lean_is_exclusive(v___x_1801_);
if (v_isSharedCheck_1836_ == 0)
{
lean_object* v_unused_1837_; 
v_unused_1837_ = lean_ctor_get(v___x_1801_, 1);
lean_dec(v_unused_1837_);
v___x_1804_ = v___x_1801_;
v_isShared_1805_ = v_isSharedCheck_1836_;
goto v_resetjp_1803_;
}
else
{
lean_inc(v_toApplicative_1802_);
lean_dec(v___x_1801_);
v___x_1804_ = lean_box(0);
v_isShared_1805_ = v_isSharedCheck_1836_;
goto v_resetjp_1803_;
}
v_resetjp_1803_:
{
lean_object* v_toFunctor_1806_; lean_object* v_toSeq_1807_; lean_object* v_toSeqLeft_1808_; lean_object* v_toSeqRight_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1834_; 
v_toFunctor_1806_ = lean_ctor_get(v_toApplicative_1802_, 0);
v_toSeq_1807_ = lean_ctor_get(v_toApplicative_1802_, 2);
v_toSeqLeft_1808_ = lean_ctor_get(v_toApplicative_1802_, 3);
v_toSeqRight_1809_ = lean_ctor_get(v_toApplicative_1802_, 4);
v_isSharedCheck_1834_ = !lean_is_exclusive(v_toApplicative_1802_);
if (v_isSharedCheck_1834_ == 0)
{
lean_object* v_unused_1835_; 
v_unused_1835_ = lean_ctor_get(v_toApplicative_1802_, 1);
lean_dec(v_unused_1835_);
v___x_1811_ = v_toApplicative_1802_;
v_isShared_1812_ = v_isSharedCheck_1834_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_toSeqRight_1809_);
lean_inc(v_toSeqLeft_1808_);
lean_inc(v_toSeq_1807_);
lean_inc(v_toFunctor_1806_);
lean_dec(v_toApplicative_1802_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1834_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___f_1813_; lean_object* v___f_1814_; lean_object* v___f_1815_; lean_object* v___f_1816_; lean_object* v___x_1817_; lean_object* v___f_1818_; lean_object* v___f_1819_; lean_object* v___f_1820_; lean_object* v___x_1822_; 
v___f_1813_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__3));
v___f_1814_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go_spec__2___closed__4));
lean_inc_ref(v_toFunctor_1806_);
v___f_1815_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1815_, 0, v_toFunctor_1806_);
v___f_1816_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1816_, 0, v_toFunctor_1806_);
v___x_1817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1817_, 0, v___f_1815_);
lean_ctor_set(v___x_1817_, 1, v___f_1816_);
v___f_1818_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1818_, 0, v_toSeqRight_1809_);
v___f_1819_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1819_, 0, v_toSeqLeft_1808_);
v___f_1820_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1820_, 0, v_toSeq_1807_);
if (v_isShared_1812_ == 0)
{
lean_ctor_set(v___x_1811_, 4, v___f_1818_);
lean_ctor_set(v___x_1811_, 3, v___f_1819_);
lean_ctor_set(v___x_1811_, 2, v___f_1820_);
lean_ctor_set(v___x_1811_, 1, v___f_1813_);
lean_ctor_set(v___x_1811_, 0, v___x_1817_);
v___x_1822_ = v___x_1811_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v___x_1817_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v___f_1813_);
lean_ctor_set(v_reuseFailAlloc_1833_, 2, v___f_1820_);
lean_ctor_set(v_reuseFailAlloc_1833_, 3, v___f_1819_);
lean_ctor_set(v_reuseFailAlloc_1833_, 4, v___f_1818_);
v___x_1822_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
lean_object* v___x_1824_; 
if (v_isShared_1805_ == 0)
{
lean_ctor_set(v___x_1804_, 1, v___f_1814_);
lean_ctor_set(v___x_1804_, 0, v___x_1822_);
v___x_1824_ = v___x_1804_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1832_; 
v_reuseFailAlloc_1832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1832_, 0, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1832_, 1, v___f_1814_);
v___x_1824_ = v_reuseFailAlloc_1832_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___f_1828_; lean_object* v___x_8667__overap_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1825_ = l_StateRefT_x27_instMonad___redArg(v___x_1824_);
v___x_1826_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg___closed__0);
v___x_1827_ = l_instInhabitedOfMonad___redArg(v___x_1825_, v___x_1826_);
v___f_1828_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1828_, 0, v___x_1827_);
v___x_8667__overap_1829_ = lean_panic_fn_borrowed(v___f_1828_, v_msg_1768_);
lean_dec_ref(v___f_1828_);
v___x_1830_ = lean_box(v___y_1769_);
lean_inc(v___y_1774_);
lean_inc_ref(v___y_1773_);
lean_inc(v___y_1772_);
lean_inc_ref(v___y_1771_);
lean_inc(v___y_1770_);
v___x_1831_ = lean_apply_7(v___x_8667__overap_1829_, v___x_1830_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1831_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1831_);
lean_dec_ref(v___x_1831_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg___boxed(lean_object* v_msg_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
uint8_t v___y_8728__boxed_1852_; lean_object* v_res_1853_; 
v___y_8728__boxed_1852_ = lean_unbox(v___y_1845_);
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v_msg_1844_, v___y_8728__boxed_1852_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
v_res_1853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1853_, 0, _res.v0);
}
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v___y_1848_);
lean_dec_ref(v___y_1847_);
lean_dec(v___y_1846_);
return v_res_1853_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0(uint8_t v_pu_1854_, lean_object* v_msg_1855_, uint8_t v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_){
_start:
{
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v_msg_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_);
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___boxed(lean_object* v_pu_1865_, lean_object* v_msg_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
uint8_t v_pu_boxed_1874_; uint8_t v___y_8866__boxed_1875_; lean_object* v_res_1876_; 
v_pu_boxed_1874_ = lean_unbox(v_pu_1865_);
v___y_8866__boxed_1875_ = lean_unbox(v___y_1867_);
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0(v_pu_boxed_1874_, v_msg_1866_, v___y_8866__boxed_1875_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_);
v_res_1876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1876_, 0, _res.v0);
}
lean_dec(v___y_1872_);
lean_dec_ref(v___y_1871_);
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
lean_dec(v___y_1868_);
return v_res_1876_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__1(void){
_start:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; 
v___x_1878_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_1879_ = lean_unsigned_to_nat(41u);
v___x_1880_ = lean_unsigned_to_nat(224u);
v___x_1881_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0));
v___x_1882_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_1883_ = l_mkPanicMessageWithDecl(v___x_1882_, v___x_1881_, v___x_1880_, v___x_1879_, v___x_1878_);
return v___x_1883_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__2(void){
_start:
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; 
v___x_1884_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_1885_ = lean_unsigned_to_nat(31u);
v___x_1886_ = lean_unsigned_to_nat(229u);
v___x_1887_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0));
v___x_1888_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_1889_ = l_mkPanicMessageWithDecl(v___x_1888_, v___x_1887_, v___x_1886_, v___x_1885_, v___x_1884_);
return v___x_1889_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__3(void){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
v___x_1890_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_1891_ = lean_unsigned_to_nat(41u);
v___x_1892_ = lean_unsigned_to_nat(228u);
v___x_1893_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0));
v___x_1894_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_1895_ = l_mkPanicMessageWithDecl(v___x_1894_, v___x_1893_, v___x_1892_, v___x_1891_, v___x_1890_);
return v___x_1895_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__4(void){
_start:
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
v___x_1896_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_1897_ = lean_unsigned_to_nat(31u);
v___x_1898_ = lean_unsigned_to_nat(233u);
v___x_1899_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0));
v___x_1900_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_1901_ = l_mkPanicMessageWithDecl(v___x_1900_, v___x_1899_, v___x_1898_, v___x_1897_, v___x_1896_);
return v___x_1901_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__5(void){
_start:
{
lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1902_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_1903_ = lean_unsigned_to_nat(41u);
v___x_1904_ = lean_unsigned_to_nat(232u);
v___x_1905_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0));
v___x_1906_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_1907_ = l_mkPanicMessageWithDecl(v___x_1906_, v___x_1905_, v___x_1904_, v___x_1903_, v___x_1902_);
return v___x_1907_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__6(void){
_start:
{
lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1908_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_1909_ = lean_unsigned_to_nat(41u);
v___x_1910_ = lean_unsigned_to_nat(237u);
v___x_1911_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0));
v___x_1912_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_1913_ = l_mkPanicMessageWithDecl(v___x_1912_, v___x_1911_, v___x_1910_, v___x_1909_, v___x_1908_);
return v___x_1913_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__7(void){
_start:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1914_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_1915_ = lean_unsigned_to_nat(41u);
v___x_1916_ = lean_unsigned_to_nat(240u);
v___x_1917_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0));
v___x_1918_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_1919_ = l_mkPanicMessageWithDecl(v___x_1918_, v___x_1917_, v___x_1916_, v___x_1915_, v___x_1914_);
return v___x_1919_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__8(void){
_start:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; 
v___x_1920_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_1921_ = lean_unsigned_to_nat(41u);
v___x_1922_ = lean_unsigned_to_nat(243u);
v___x_1923_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0));
v___x_1924_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_1925_ = l_mkPanicMessageWithDecl(v___x_1924_, v___x_1923_, v___x_1922_, v___x_1921_, v___x_1920_);
return v___x_1925_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__9(void){
_start:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v___x_1926_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__2));
v___x_1927_ = lean_unsigned_to_nat(41u);
v___x_1928_ = lean_unsigned_to_nat(246u);
v___x_1929_ = ((lean_object*)(l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__0));
v___x_1930_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr_go___closed__0));
v___x_1931_ = l_mkPanicMessageWithDecl(v___x_1930_, v___x_1929_, v___x_1928_, v___x_1927_, v___x_1926_);
return v___x_1931_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl(uint8_t v_pu_1932_, lean_object* v_decl_1933_, uint8_t v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_){
_start:
{
switch(lean_ptr_tag(v_decl_1933_))
{
case 0:
{
lean_object* v_decl_1941_; lean_object* v___x_1943_; uint8_t v_isShared_1944_; uint8_t v_isSharedCheck_1952_; 
v_decl_1941_ = lean_ctor_get(v_decl_1933_, 0);
v_isSharedCheck_1952_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_1952_ == 0)
{
v___x_1943_ = v_decl_1933_;
v_isShared_1944_ = v_isSharedCheck_1952_;
goto v_resetjp_1942_;
}
else
{
lean_inc(v_decl_1941_);
lean_dec(v_decl_1933_);
v___x_1943_ = lean_box(0);
v_isShared_1944_ = v_isSharedCheck_1952_;
goto v_resetjp_1942_;
}
v_resetjp_1942_:
{
lean_object* v___y_1945_; uint8_t v___y_1946_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeLetDecl(v_pu_1932_, v_decl_1941_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
v___y_1945_ = _res.v0;
v___y_1946_ = _res.v1;
}
if (v___y_1946_ == 0)
{
lean_object* v___x_1948_; 
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 0, v___y_1945_);
v___x_1948_ = v___x_1943_;
goto v_reusejp_1947_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v___y_1945_);
v___x_1948_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1947_;
}
v_reusejp_1947_:
{
uint8_t v_tag_1949_; 
v_tag_1949_ = 0;
struct lean_results_1 _res = {v___x_1948_, v_tag_1949_};
return _res;
}
}
else
{
uint8_t v_tag_1951_; 
lean_del_object(v___x_1943_);
v_tag_1951_ = 1;
struct lean_results_1 _res = {v___y_1945_, v_tag_1951_};
return _res;
}
}
}
case 1:
{
lean_object* v_decl_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1964_; 
v_decl_1953_ = lean_ctor_get(v_decl_1933_, 0);
v_isSharedCheck_1964_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_1964_ == 0)
{
v___x_1955_ = v_decl_1933_;
v_isShared_1956_ = v_isSharedCheck_1964_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_decl_1953_);
lean_dec(v_decl_1933_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1964_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___y_1957_; uint8_t v___y_1958_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeFunDecl(v_pu_1932_, v_decl_1953_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
v___y_1957_ = _res.v0;
v___y_1958_ = _res.v1;
}
if (v___y_1958_ == 0)
{
lean_object* v___x_1960_; 
if (v_isShared_1956_ == 0)
{
lean_ctor_set(v___x_1955_, 0, v___y_1957_);
v___x_1960_ = v___x_1955_;
goto v_reusejp_1959_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v___y_1957_);
v___x_1960_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1959_;
}
v_reusejp_1959_:
{
uint8_t v_tag_1961_; 
v_tag_1961_ = 0;
struct lean_results_1 _res = {v___x_1960_, v_tag_1961_};
return _res;
}
}
else
{
uint8_t v_tag_1963_; 
lean_del_object(v___x_1955_);
v_tag_1963_ = 1;
struct lean_results_1 _res = {v___y_1957_, v_tag_1963_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_1965_; lean_object* v___x_1967_; uint8_t v_isShared_1968_; uint8_t v_isSharedCheck_1976_; 
v_decl_1965_ = lean_ctor_get(v_decl_1933_, 0);
v_isSharedCheck_1976_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_1976_ == 0)
{
v___x_1967_ = v_decl_1933_;
v_isShared_1968_ = v_isSharedCheck_1976_;
goto v_resetjp_1966_;
}
else
{
lean_inc(v_decl_1965_);
lean_dec(v_decl_1933_);
v___x_1967_ = lean_box(0);
v_isShared_1968_ = v_isSharedCheck_1976_;
goto v_resetjp_1966_;
}
v_resetjp_1966_:
{
lean_object* v___y_1969_; uint8_t v___y_1970_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeFunDecl(v_pu_1932_, v_decl_1965_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
v___y_1969_ = _res.v0;
v___y_1970_ = _res.v1;
}
if (v___y_1970_ == 0)
{
lean_object* v___x_1972_; 
if (v_isShared_1968_ == 0)
{
lean_ctor_set(v___x_1967_, 0, v___y_1969_);
v___x_1972_ = v___x_1967_;
goto v_reusejp_1971_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v___y_1969_);
v___x_1972_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1971_;
}
v_reusejp_1971_:
{
uint8_t v_tag_1973_; 
v_tag_1973_ = 0;
struct lean_results_1 _res = {v___x_1972_, v_tag_1973_};
return _res;
}
}
else
{
uint8_t v_tag_1975_; 
lean_del_object(v___x_1967_);
v_tag_1975_ = 1;
struct lean_results_1 _res = {v___y_1969_, v_tag_1975_};
return _res;
}
}
}
case 3:
{
lean_object* v_fvarId_1977_; lean_object* v_i_1978_; lean_object* v_y_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_1996_; 
v_fvarId_1977_ = lean_ctor_get(v_decl_1933_, 0);
v_i_1978_ = lean_ctor_get(v_decl_1933_, 1);
v_y_1979_ = lean_ctor_get(v_decl_1933_, 2);
v_isSharedCheck_1996_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_1996_ == 0)
{
v___x_1981_ = v_decl_1933_;
v_isShared_1982_ = v_isSharedCheck_1996_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_y_1979_);
lean_inc(v_i_1978_);
lean_inc(v_fvarId_1977_);
lean_dec(v_decl_1933_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_1996_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
uint8_t v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1983_ = 1;
v___x_1984_ = lean_st_ref_get(v_a_1935_);
v___x_1985_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_1984_, v_fvarId_1977_, v___x_1983_);
lean_dec(v___x_1984_);
if (lean_obj_tag(v___x_1985_) == 0)
{
lean_object* v_fvarId_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1990_; 
v_fvarId_1986_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_fvarId_1986_);
lean_dec_ref_known(v___x_1985_, 1);
v___x_1987_ = lean_st_ref_get(v_a_1935_);
v___x_1988_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_1932_, v___x_1987_, v_y_1979_, v___x_1983_);
lean_dec(v___x_1987_);
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 2, v___x_1988_);
lean_ctor_set(v___x_1981_, 0, v_fvarId_1986_);
v___x_1990_ = v___x_1981_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_fvarId_1986_);
lean_ctor_set(v_reuseFailAlloc_1992_, 1, v_i_1978_);
lean_ctor_set(v_reuseFailAlloc_1992_, 2, v___x_1988_);
v___x_1990_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
uint8_t v_tag_1991_; 
v_tag_1991_ = 0;
struct lean_results_1 _res = {v___x_1990_, v_tag_1991_};
return _res;
}
}
else
{
lean_object* v___x_1993_; 
lean_dec(v___x_1985_);
lean_del_object(v___x_1981_);
lean_dec(v_y_1979_);
lean_dec(v_i_1978_);
v___x_1993_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__1, &l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__1_once, _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v___x_1993_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
}
}
}
case 4:
{
lean_object* v_fvarId_1997_; lean_object* v_i_1998_; lean_object* v_y_1999_; lean_object* v___x_2001_; uint8_t v_isShared_2002_; uint8_t v_isSharedCheck_2020_; 
v_fvarId_1997_ = lean_ctor_get(v_decl_1933_, 0);
v_i_1998_ = lean_ctor_get(v_decl_1933_, 1);
v_y_1999_ = lean_ctor_get(v_decl_1933_, 2);
v_isSharedCheck_2020_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_2020_ == 0)
{
v___x_2001_ = v_decl_1933_;
v_isShared_2002_ = v_isSharedCheck_2020_;
goto v_resetjp_2000_;
}
else
{
lean_inc(v_y_1999_);
lean_inc(v_i_1998_);
lean_inc(v_fvarId_1997_);
lean_dec(v_decl_1933_);
v___x_2001_ = lean_box(0);
v_isShared_2002_ = v_isSharedCheck_2020_;
goto v_resetjp_2000_;
}
v_resetjp_2000_:
{
uint8_t v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2003_ = 1;
v___x_2004_ = lean_st_ref_get(v_a_1935_);
v___x_2005_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_2004_, v_fvarId_1997_, v___x_2003_);
lean_dec(v___x_2004_);
if (lean_obj_tag(v___x_2005_) == 0)
{
lean_object* v_fvarId_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; 
v_fvarId_2006_ = lean_ctor_get(v___x_2005_, 0);
lean_inc(v_fvarId_2006_);
lean_dec_ref_known(v___x_2005_, 1);
v___x_2007_ = lean_st_ref_get(v_a_1935_);
v___x_2008_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_2007_, v_y_1999_, v___x_2003_);
lean_dec(v___x_2007_);
if (lean_obj_tag(v___x_2008_) == 0)
{
lean_object* v_fvarId_2009_; lean_object* v___x_2011_; 
v_fvarId_2009_ = lean_ctor_get(v___x_2008_, 0);
lean_inc(v_fvarId_2009_);
lean_dec_ref_known(v___x_2008_, 1);
if (v_isShared_2002_ == 0)
{
lean_ctor_set(v___x_2001_, 2, v_fvarId_2009_);
lean_ctor_set(v___x_2001_, 0, v_fvarId_2006_);
v___x_2011_ = v___x_2001_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(4, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v_fvarId_2006_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_i_1998_);
lean_ctor_set(v_reuseFailAlloc_2013_, 2, v_fvarId_2009_);
v___x_2011_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
uint8_t v_tag_2012_; 
v_tag_2012_ = 0;
struct lean_results_1 _res = {v___x_2011_, v_tag_2012_};
return _res;
}
}
else
{
lean_object* v___x_2014_; 
lean_dec(v___x_2008_);
lean_dec(v_fvarId_2006_);
lean_del_object(v___x_2001_);
lean_dec(v_i_1998_);
v___x_2014_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__2, &l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__2_once, _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__2);
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v___x_2014_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
}
}
else
{
lean_object* v___x_2017_; 
lean_dec(v___x_2005_);
lean_del_object(v___x_2001_);
lean_dec(v_y_1999_);
lean_dec(v_i_1998_);
v___x_2017_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__3, &l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__3_once, _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v___x_2017_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
}
}
}
case 5:
{
lean_object* v_fvarId_2021_; lean_object* v_i_2022_; lean_object* v_offset_2023_; lean_object* v_y_2024_; lean_object* v_ty_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2048_; 
v_fvarId_2021_ = lean_ctor_get(v_decl_1933_, 0);
v_i_2022_ = lean_ctor_get(v_decl_1933_, 1);
v_offset_2023_ = lean_ctor_get(v_decl_1933_, 2);
v_y_2024_ = lean_ctor_get(v_decl_1933_, 3);
v_ty_2025_ = lean_ctor_get(v_decl_1933_, 4);
v_isSharedCheck_2048_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_2027_ = v_decl_1933_;
v_isShared_2028_ = v_isSharedCheck_2048_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_ty_2025_);
lean_inc(v_y_2024_);
lean_inc(v_offset_2023_);
lean_inc(v_i_2022_);
lean_inc(v_fvarId_2021_);
lean_dec(v_decl_1933_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2048_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
uint8_t v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___x_2029_ = 1;
v___x_2030_ = lean_st_ref_get(v_a_1935_);
v___x_2031_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_2030_, v_fvarId_2021_, v___x_2029_);
lean_dec(v___x_2030_);
if (lean_obj_tag(v___x_2031_) == 0)
{
lean_object* v_fvarId_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; 
v_fvarId_2032_ = lean_ctor_get(v___x_2031_, 0);
lean_inc(v_fvarId_2032_);
lean_dec_ref_known(v___x_2031_, 1);
v___x_2033_ = lean_st_ref_get(v_a_1935_);
v___x_2034_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_2033_, v_y_2024_, v___x_2029_);
lean_dec(v___x_2033_);
if (lean_obj_tag(v___x_2034_) == 0)
{
lean_object* v_fvarId_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2039_; 
v_fvarId_2035_ = lean_ctor_get(v___x_2034_, 0);
lean_inc(v_fvarId_2035_);
lean_dec_ref_known(v___x_2034_, 1);
v___x_2036_ = lean_st_ref_get(v_a_1935_);
v___x_2037_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1932_, v___x_2036_, v___x_2029_, v_ty_2025_);
lean_dec(v___x_2036_);
if (v_isShared_2028_ == 0)
{
lean_ctor_set(v___x_2027_, 4, v___x_2037_);
lean_ctor_set(v___x_2027_, 3, v_fvarId_2035_);
lean_ctor_set(v___x_2027_, 0, v_fvarId_2032_);
v___x_2039_ = v___x_2027_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2041_; 
v_reuseFailAlloc_2041_ = lean_alloc_ctor(5, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2041_, 0, v_fvarId_2032_);
lean_ctor_set(v_reuseFailAlloc_2041_, 1, v_i_2022_);
lean_ctor_set(v_reuseFailAlloc_2041_, 2, v_offset_2023_);
lean_ctor_set(v_reuseFailAlloc_2041_, 3, v_fvarId_2035_);
lean_ctor_set(v_reuseFailAlloc_2041_, 4, v___x_2037_);
v___x_2039_ = v_reuseFailAlloc_2041_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
uint8_t v_tag_2040_; 
v_tag_2040_ = 0;
struct lean_results_1 _res = {v___x_2039_, v_tag_2040_};
return _res;
}
}
else
{
lean_object* v___x_2042_; 
lean_dec(v___x_2034_);
lean_dec(v_fvarId_2032_);
lean_del_object(v___x_2027_);
lean_dec_ref(v_ty_2025_);
lean_dec(v_offset_2023_);
lean_dec(v_i_2022_);
v___x_2042_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__4, &l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__4_once, _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__4);
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v___x_2042_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
}
}
else
{
lean_object* v___x_2045_; 
lean_dec(v___x_2031_);
lean_del_object(v___x_2027_);
lean_dec_ref(v_ty_2025_);
lean_dec(v_y_2024_);
lean_dec(v_offset_2023_);
lean_dec(v_i_2022_);
v___x_2045_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__5, &l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__5_once, _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__5);
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v___x_2045_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
}
}
}
case 6:
{
lean_object* v_fvarId_2049_; lean_object* v_cidx_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2065_; 
v_fvarId_2049_ = lean_ctor_get(v_decl_1933_, 0);
v_cidx_2050_ = lean_ctor_get(v_decl_1933_, 1);
v_isSharedCheck_2065_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_2065_ == 0)
{
v___x_2052_ = v_decl_1933_;
v_isShared_2053_ = v_isSharedCheck_2065_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_cidx_2050_);
lean_inc(v_fvarId_2049_);
lean_dec(v_decl_1933_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2065_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
uint8_t v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; 
v___x_2054_ = 1;
v___x_2055_ = lean_st_ref_get(v_a_1935_);
v___x_2056_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_2055_, v_fvarId_2049_, v___x_2054_);
lean_dec(v___x_2055_);
if (lean_obj_tag(v___x_2056_) == 0)
{
lean_object* v_fvarId_2057_; lean_object* v___x_2059_; 
v_fvarId_2057_ = lean_ctor_get(v___x_2056_, 0);
lean_inc(v_fvarId_2057_);
lean_dec_ref_known(v___x_2056_, 1);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 0, v_fvarId_2057_);
v___x_2059_ = v___x_2052_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v_fvarId_2057_);
lean_ctor_set(v_reuseFailAlloc_2061_, 1, v_cidx_2050_);
v___x_2059_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
uint8_t v_tag_2060_; 
v_tag_2060_ = 0;
struct lean_results_1 _res = {v___x_2059_, v_tag_2060_};
return _res;
}
}
else
{
lean_object* v___x_2062_; 
lean_dec(v___x_2056_);
lean_del_object(v___x_2052_);
lean_dec(v_cidx_2050_);
v___x_2062_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__6, &l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__6_once, _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__6);
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v___x_2062_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
}
}
}
case 7:
{
lean_object* v_fvarId_2066_; lean_object* v_n_2067_; uint8_t v_check_2068_; uint8_t v_persistent_2069_; lean_object* v___x_2071_; uint8_t v_isShared_2072_; uint8_t v_isSharedCheck_2084_; 
v_fvarId_2066_ = lean_ctor_get(v_decl_1933_, 0);
v_n_2067_ = lean_ctor_get(v_decl_1933_, 1);
v_check_2068_ = lean_ctor_get_uint8(v_decl_1933_, sizeof(void*)*2);
v_persistent_2069_ = lean_ctor_get_uint8(v_decl_1933_, sizeof(void*)*2 + 1);
v_isSharedCheck_2084_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_2084_ == 0)
{
v___x_2071_ = v_decl_1933_;
v_isShared_2072_ = v_isSharedCheck_2084_;
goto v_resetjp_2070_;
}
else
{
lean_inc(v_n_2067_);
lean_inc(v_fvarId_2066_);
lean_dec(v_decl_1933_);
v___x_2071_ = lean_box(0);
v_isShared_2072_ = v_isSharedCheck_2084_;
goto v_resetjp_2070_;
}
v_resetjp_2070_:
{
uint8_t v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2073_ = 1;
v___x_2074_ = lean_st_ref_get(v_a_1935_);
v___x_2075_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_2074_, v_fvarId_2066_, v___x_2073_);
lean_dec(v___x_2074_);
if (lean_obj_tag(v___x_2075_) == 0)
{
lean_object* v_fvarId_2076_; lean_object* v___x_2078_; 
v_fvarId_2076_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_fvarId_2076_);
lean_dec_ref_known(v___x_2075_, 1);
if (v_isShared_2072_ == 0)
{
lean_ctor_set(v___x_2071_, 0, v_fvarId_2076_);
v___x_2078_ = v___x_2071_;
goto v_reusejp_2077_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(7, 2, 2);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v_fvarId_2076_);
lean_ctor_set(v_reuseFailAlloc_2080_, 1, v_n_2067_);
lean_ctor_set_uint8(v_reuseFailAlloc_2080_, sizeof(void*)*2, v_check_2068_);
lean_ctor_set_uint8(v_reuseFailAlloc_2080_, sizeof(void*)*2 + 1, v_persistent_2069_);
v___x_2078_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2077_;
}
v_reusejp_2077_:
{
uint8_t v_tag_2079_; 
v_tag_2079_ = 0;
struct lean_results_1 _res = {v___x_2078_, v_tag_2079_};
return _res;
}
}
else
{
lean_object* v___x_2081_; 
lean_dec(v___x_2075_);
lean_del_object(v___x_2071_);
lean_dec(v_n_2067_);
v___x_2081_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__7, &l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__7_once, _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__7);
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v___x_2081_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
}
}
}
case 8:
{
lean_object* v_fvarId_2085_; lean_object* v_n_2086_; uint8_t v_check_2087_; uint8_t v_persistent_2088_; lean_object* v_objs_x3f_2089_; lean_object* v___x_2091_; uint8_t v_isShared_2092_; uint8_t v_isSharedCheck_2104_; 
v_fvarId_2085_ = lean_ctor_get(v_decl_1933_, 0);
v_n_2086_ = lean_ctor_get(v_decl_1933_, 1);
v_check_2087_ = lean_ctor_get_uint8(v_decl_1933_, sizeof(void*)*3);
v_persistent_2088_ = lean_ctor_get_uint8(v_decl_1933_, sizeof(void*)*3 + 1);
v_objs_x3f_2089_ = lean_ctor_get(v_decl_1933_, 2);
v_isSharedCheck_2104_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_2104_ == 0)
{
v___x_2091_ = v_decl_1933_;
v_isShared_2092_ = v_isSharedCheck_2104_;
goto v_resetjp_2090_;
}
else
{
lean_inc(v_objs_x3f_2089_);
lean_inc(v_n_2086_);
lean_inc(v_fvarId_2085_);
lean_dec(v_decl_1933_);
v___x_2091_ = lean_box(0);
v_isShared_2092_ = v_isSharedCheck_2104_;
goto v_resetjp_2090_;
}
v_resetjp_2090_:
{
uint8_t v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; 
v___x_2093_ = 1;
v___x_2094_ = lean_st_ref_get(v_a_1935_);
v___x_2095_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_2094_, v_fvarId_2085_, v___x_2093_);
lean_dec(v___x_2094_);
if (lean_obj_tag(v___x_2095_) == 0)
{
lean_object* v_fvarId_2096_; lean_object* v___x_2098_; 
v_fvarId_2096_ = lean_ctor_get(v___x_2095_, 0);
lean_inc(v_fvarId_2096_);
lean_dec_ref_known(v___x_2095_, 1);
if (v_isShared_2092_ == 0)
{
lean_ctor_set(v___x_2091_, 0, v_fvarId_2096_);
v___x_2098_ = v___x_2091_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(8, 3, 2);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v_fvarId_2096_);
lean_ctor_set(v_reuseFailAlloc_2100_, 1, v_n_2086_);
lean_ctor_set(v_reuseFailAlloc_2100_, 2, v_objs_x3f_2089_);
lean_ctor_set_uint8(v_reuseFailAlloc_2100_, sizeof(void*)*3, v_check_2087_);
lean_ctor_set_uint8(v_reuseFailAlloc_2100_, sizeof(void*)*3 + 1, v_persistent_2088_);
v___x_2098_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2097_;
}
v_reusejp_2097_:
{
uint8_t v_tag_2099_; 
v_tag_2099_ = 0;
struct lean_results_1 _res = {v___x_2098_, v_tag_2099_};
return _res;
}
}
else
{
lean_object* v___x_2101_; 
lean_dec(v___x_2095_);
lean_del_object(v___x_2091_);
lean_dec(v_objs_x3f_2089_);
lean_dec(v_n_2086_);
v___x_2101_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__8, &l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__8_once, _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__8);
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v___x_2101_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
}
}
}
case 9:
{
lean_object* v_fvarId_2105_; lean_object* v___x_2107_; uint8_t v_isShared_2108_; uint8_t v_isSharedCheck_2120_; 
v_fvarId_2105_ = lean_ctor_get(v_decl_1933_, 0);
v_isSharedCheck_2120_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_2120_ == 0)
{
v___x_2107_ = v_decl_1933_;
v_isShared_2108_ = v_isSharedCheck_2120_;
goto v_resetjp_2106_;
}
else
{
lean_inc(v_fvarId_2105_);
lean_dec(v_decl_1933_);
v___x_2107_ = lean_box(0);
v_isShared_2108_ = v_isSharedCheck_2120_;
goto v_resetjp_2106_;
}
v_resetjp_2106_:
{
uint8_t v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; 
v___x_2109_ = 1;
v___x_2110_ = lean_st_ref_get(v_a_1935_);
v___x_2111_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v___x_2110_, v_fvarId_2105_, v___x_2109_);
lean_dec(v___x_2110_);
if (lean_obj_tag(v___x_2111_) == 0)
{
lean_object* v_fvarId_2112_; lean_object* v___x_2114_; 
v_fvarId_2112_ = lean_ctor_get(v___x_2111_, 0);
lean_inc(v_fvarId_2112_);
lean_dec_ref_known(v___x_2111_, 1);
if (v_isShared_2108_ == 0)
{
lean_ctor_set(v___x_2107_, 0, v_fvarId_2112_);
v___x_2114_ = v___x_2107_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2116_; 
v_reuseFailAlloc_2116_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2116_, 0, v_fvarId_2112_);
v___x_2114_ = v_reuseFailAlloc_2116_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
uint8_t v_tag_2115_; 
v_tag_2115_ = 0;
struct lean_results_1 _res = {v___x_2114_, v_tag_2115_};
return _res;
}
}
else
{
lean_object* v___x_2117_; 
lean_dec(v___x_2111_);
lean_del_object(v___x_2107_);
v___x_2117_ = lean_obj_once(&l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__9, &l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__9_once, _init_l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___closed__9);
return l_panic___at___00Lean_Compiler_LCNF_Internalize_internalizeCodeDecl_spec__0___redArg(v___x_2117_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
}
}
}
case 10:
{
lean_object* v_results_2121_; lean_object* v_fn_2122_; lean_object* v_args_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2139_; 
v_results_2121_ = lean_ctor_get(v_decl_1933_, 0);
v_fn_2122_ = lean_ctor_get(v_decl_1933_, 1);
v_args_2123_ = lean_ctor_get(v_decl_1933_, 2);
v_isSharedCheck_2139_ = !lean_is_exclusive(v_decl_1933_);
if (v_isSharedCheck_2139_ == 0)
{
v___x_2125_ = v_decl_1933_;
v_isShared_2126_ = v_isSharedCheck_2139_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_args_2123_);
lean_inc(v_fn_2122_);
lean_inc(v_results_2121_);
lean_dec(v_decl_1933_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2139_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___y_2127_; uint8_t v___y_2128_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeArgs(v_pu_1932_, v_args_2123_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
v___y_2127_ = _res.v0;
v___y_2128_ = _res.v1;
}
if (v___y_2128_ == 0)
{
size_t v_sz_2129_; size_t v___x_2130_; lean_object* v___y_2131_; uint8_t v___y_2132_; 
v_sz_2129_ = lean_array_size(v_results_2121_);
v___x_2130_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0(v_pu_1932_, v_sz_2129_, v___x_2130_, v_results_2121_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
v___y_2131_ = _res.v0;
v___y_2132_ = _res.v1;
}
if (v___y_2132_ == 0)
{
lean_object* v___x_2134_; 
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 2, v___y_2127_);
lean_ctor_set(v___x_2125_, 0, v___y_2131_);
v___x_2134_ = v___x_2125_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v___y_2131_);
lean_ctor_set(v_reuseFailAlloc_2136_, 1, v_fn_2122_);
lean_ctor_set(v_reuseFailAlloc_2136_, 2, v___y_2127_);
v___x_2134_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
uint8_t v_tag_2135_; 
v_tag_2135_ = 0;
struct lean_results_1 _res = {v___x_2134_, v_tag_2135_};
return _res;
}
}
else
{
uint8_t v_tag_2137_; 
lean_dec(v___y_2127_);
lean_del_object(v___x_2125_);
lean_dec(v_fn_2122_);
v_tag_2137_ = 1;
struct lean_results_1 _res = {v___y_2131_, v_tag_2137_};
return _res;
}
}
else
{
uint8_t v_tag_2138_; 
lean_del_object(v___x_2125_);
lean_dec(v_fn_2122_);
lean_dec_ref(v_results_2121_);
v_tag_2138_ = 1;
struct lean_results_1 _res = {v___y_2127_, v_tag_2138_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl___boxed(lean_object* v_pu_2140_, lean_object* v_decl_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_){
_start:
{
uint8_t v_pu_boxed_2149_; uint8_t v_a_boxed_2150_; lean_object* v_res_2151_; 
v_pu_boxed_2149_ = lean_unbox(v_pu_2140_);
v_a_boxed_2150_ = lean_unbox(v_a_2142_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl(v_pu_boxed_2149_, v_decl_2141_, v_a_boxed_2150_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_);
v_res_2151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2151_, 0, _res.v0);
}
lean_dec(v_a_2147_);
lean_dec_ref(v_a_2146_);
lean_dec(v_a_2145_);
lean_dec_ref(v_a_2144_);
lean_dec(v_a_2143_);
return v_res_2151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_internalize(uint8_t v_pu_2152_, lean_object* v_code_2153_, lean_object* v_s_2154_, uint8_t v_uniqueIdents_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_){
_start:
{
lean_object* v___x_2161_; lean_object* v___y_2162_; uint8_t v___y_2163_; 
v___x_2161_ = lean_st_mk_ref(v_s_2154_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v_pu_2152_, v_code_2153_, v_uniqueIdents_2155_, v___x_2161_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_);
v___y_2162_ = _res.v0;
v___y_2163_ = _res.v1;
}
if (v___y_2163_ == 0)
{
lean_object* v___x_2164_; uint8_t v_tag_2165_; 
v___x_2164_ = lean_st_ref_get(v___x_2161_);
lean_dec(v___x_2161_);
lean_dec(v___x_2164_);
v_tag_2165_ = 0;
struct lean_results_1 _res = {v___y_2162_, v_tag_2165_};
return _res;
}
else
{
lean_dec(v___x_2161_);
struct lean_results_1 _res = {v___y_2162_, v___y_2163_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_internalize___boxed(lean_object* v_pu_2166_, lean_object* v_code_2167_, lean_object* v_s_2168_, lean_object* v_uniqueIdents_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_){
_start:
{
uint8_t v_pu_boxed_2175_; uint8_t v_uniqueIdents_boxed_2176_; lean_object* v_res_2177_; 
v_pu_boxed_2175_ = lean_unbox(v_pu_2166_);
v_uniqueIdents_boxed_2176_ = lean_unbox(v_uniqueIdents_2169_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_internalize(v_pu_boxed_2175_, v_code_2167_, v_s_2168_, v_uniqueIdents_boxed_2176_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_);
v_res_2177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2177_, 0, _res.v0);
}
lean_dec(v_a_2173_);
lean_dec_ref(v_a_2172_);
lean_dec(v_a_2171_);
lean_dec_ref(v_a_2170_);
return v_res_2177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0___redArg(lean_object* v_f_2178_, lean_object* v_v_2179_, uint8_t v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_){
_start:
{
if (lean_ptr_tag(v_v_2179_) == 0)
{
lean_object* v_code_2187_; lean_object* v___x_2189_; uint8_t v_isShared_2190_; uint8_t v_isSharedCheck_2200_; 
v_code_2187_ = lean_ctor_get(v_v_2179_, 0);
v_isSharedCheck_2200_ = !lean_is_exclusive(v_v_2179_);
if (v_isSharedCheck_2200_ == 0)
{
v___x_2189_ = v_v_2179_;
v_isShared_2190_ = v_isSharedCheck_2200_;
goto v_resetjp_2188_;
}
else
{
lean_inc(v_code_2187_);
lean_dec(v_v_2179_);
v___x_2189_ = lean_box(0);
v_isShared_2190_ = v_isSharedCheck_2200_;
goto v_resetjp_2188_;
}
v_resetjp_2188_:
{
lean_object* v___x_2191_; lean_object* v___x_2192_; 
v___x_2191_ = lean_box(v___y_2180_);
lean_inc(v___y_2185_);
lean_inc_ref(v___y_2184_);
lean_inc(v___y_2183_);
lean_inc_ref(v___y_2182_);
lean_inc(v___y_2181_);
v___x_2192_ = lean_apply_8(v_f_2178_, v_code_2187_, v___x_2191_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_, lean_box(0));
if (lean_ptr_tag(v___x_2192_) == 0)
{
lean_object* v_a_2193_; lean_object* v___x_2195_; 
v_a_2193_ = lean_ctor_get(v___x_2192_, 0);
lean_inc(v_a_2193_);
lean_dec_ref_known(v___x_2192_, 1);
if (v_isShared_2190_ == 0)
{
lean_ctor_set(v___x_2189_, 0, v_a_2193_);
v___x_2195_ = v___x_2189_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v_a_2193_);
v___x_2195_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
uint8_t v_tag_2196_; 
v_tag_2196_ = 0;
struct lean_results_1 _res = {v___x_2195_, v_tag_2196_};
return _res;
}
}
else
{
lean_object* v_a_2198_; uint8_t v_tag_2199_; 
lean_del_object(v___x_2189_);
v_a_2198_ = lean_ctor_get(v___x_2192_, 0);
lean_inc(v_a_2198_);
lean_dec_ref_known(v___x_2192_, 1);
v_tag_2199_ = 1;
struct lean_results_1 _res = {v_a_2198_, v_tag_2199_};
return _res;
}
}
}
else
{
uint8_t v_tag_2201_; 
lean_dec_ref(v_f_2178_);
v_tag_2201_ = 0;
struct lean_results_1 _res = {v_v_2179_, v_tag_2201_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0___redArg___boxed(lean_object* v_f_2202_, lean_object* v_v_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_){
_start:
{
uint8_t v___y_1067__boxed_2211_; lean_object* v_res_2212_; 
v___y_1067__boxed_2211_ = lean_unbox(v___y_2204_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0___redArg(v_f_2202_, v_v_2203_, v___y_1067__boxed_2211_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_);
v_res_2212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2212_, 0, _res.v0);
}
lean_dec(v___y_2209_);
lean_dec_ref(v___y_2208_);
lean_dec(v___y_2207_);
lean_dec_ref(v___y_2206_);
lean_dec(v___y_2205_);
return v_res_2212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0(uint8_t v_pu_2213_, lean_object* v_f_2214_, lean_object* v_v_2215_, uint8_t v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0___redArg(v_f_2214_, v_v_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0___boxed(lean_object* v_pu_2225_, lean_object* v_f_2226_, lean_object* v_v_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_){
_start:
{
uint8_t v_pu_boxed_2235_; uint8_t v___y_1121__boxed_2236_; lean_object* v_res_2237_; 
v_pu_boxed_2235_ = lean_unbox(v_pu_2225_);
v___y_1121__boxed_2236_ = lean_unbox(v___y_2228_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0(v_pu_boxed_2235_, v_f_2226_, v_v_2227_, v___y_1121__boxed_2236_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v_res_2237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2237_, 0, _res.v0);
}
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec(v___y_2229_);
return v_res_2237_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go(uint8_t v_pu_2238_, lean_object* v_decl_2239_, uint8_t v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_){
_start:
{
lean_object* v_toSignature_2247_; lean_object* v_value_2248_; uint8_t v_recursive_2249_; lean_object* v_inlineAttr_x3f_2250_; lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2283_; 
v_toSignature_2247_ = lean_ctor_get(v_decl_2239_, 0);
v_value_2248_ = lean_ctor_get(v_decl_2239_, 1);
v_recursive_2249_ = lean_ctor_get_uint8(v_decl_2239_, sizeof(void*)*3);
v_inlineAttr_x3f_2250_ = lean_ctor_get(v_decl_2239_, 2);
v_isSharedCheck_2283_ = !lean_is_exclusive(v_decl_2239_);
if (v_isSharedCheck_2283_ == 0)
{
v___x_2252_ = v_decl_2239_;
v_isShared_2253_ = v_isSharedCheck_2283_;
goto v_resetjp_2251_;
}
else
{
lean_inc(v_inlineAttr_x3f_2250_);
lean_inc(v_value_2248_);
lean_inc(v_toSignature_2247_);
lean_dec(v_decl_2239_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2283_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
lean_object* v_name_2254_; lean_object* v_levelParams_2255_; lean_object* v_type_2256_; lean_object* v_params_2257_; uint8_t v_safe_2258_; lean_object* v___x_2260_; uint8_t v_isShared_2261_; uint8_t v_isSharedCheck_2282_; 
v_name_2254_ = lean_ctor_get(v_toSignature_2247_, 0);
v_levelParams_2255_ = lean_ctor_get(v_toSignature_2247_, 1);
v_type_2256_ = lean_ctor_get(v_toSignature_2247_, 2);
v_params_2257_ = lean_ctor_get(v_toSignature_2247_, 3);
v_safe_2258_ = lean_ctor_get_uint8(v_toSignature_2247_, sizeof(void*)*4);
v_isSharedCheck_2282_ = !lean_is_exclusive(v_toSignature_2247_);
if (v_isSharedCheck_2282_ == 0)
{
v___x_2260_ = v_toSignature_2247_;
v_isShared_2261_ = v_isSharedCheck_2282_;
goto v_resetjp_2259_;
}
else
{
lean_inc(v_params_2257_);
lean_inc(v_type_2256_);
lean_inc(v_levelParams_2255_);
lean_inc(v_name_2254_);
lean_dec(v_toSignature_2247_);
v___x_2260_ = lean_box(0);
v_isShared_2261_ = v_isSharedCheck_2282_;
goto v_resetjp_2259_;
}
v_resetjp_2259_:
{
lean_object* v___y_2262_; uint8_t v___y_2263_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Internalize_internalizeExpr(v_pu_2238_, v_type_2256_, v_a_2240_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (v___y_2263_ == 0)
{
size_t v_sz_2264_; size_t v___x_2265_; lean_object* v___y_2266_; uint8_t v___y_2267_; 
v_sz_2264_ = lean_array_size(v_params_2257_);
v___x_2265_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Internalize_internalizeFunDecl_spec__0(v_pu_2238_, v_sz_2264_, v___x_2265_, v_params_2257_, v_a_2240_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_);
v___y_2266_ = _res.v0;
v___y_2267_ = _res.v1;
}
if (v___y_2267_ == 0)
{
lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___y_2270_; uint8_t v___y_2271_; 
v___x_2268_ = lean_box(v_pu_2238_);
v___x_2269_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Internalize_internalizeCode___boxed), 9, 1);
lean_closure_set(v___x_2269_, 0, v___x_2268_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go_spec__0___redArg(v___x_2269_, v_value_2248_, v_a_2240_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_);
v___y_2270_ = _res.v0;
v___y_2271_ = _res.v1;
}
if (v___y_2271_ == 0)
{
lean_object* v___x_2273_; 
if (v_isShared_2261_ == 0)
{
lean_ctor_set(v___x_2260_, 3, v___y_2266_);
lean_ctor_set(v___x_2260_, 2, v___y_2262_);
v___x_2273_ = v___x_2260_;
goto v_reusejp_2272_;
}
else
{
lean_object* v_reuseFailAlloc_2278_; 
v_reuseFailAlloc_2278_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2278_, 0, v_name_2254_);
lean_ctor_set(v_reuseFailAlloc_2278_, 1, v_levelParams_2255_);
lean_ctor_set(v_reuseFailAlloc_2278_, 2, v___y_2262_);
lean_ctor_set(v_reuseFailAlloc_2278_, 3, v___y_2266_);
lean_ctor_set_uint8(v_reuseFailAlloc_2278_, sizeof(void*)*4, v_safe_2258_);
v___x_2273_ = v_reuseFailAlloc_2278_;
goto v_reusejp_2272_;
}
v_reusejp_2272_:
{
lean_object* v___x_2275_; 
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 1, v___y_2270_);
lean_ctor_set(v___x_2252_, 0, v___x_2273_);
v___x_2275_ = v___x_2252_;
goto v_reusejp_2274_;
}
else
{
lean_object* v_reuseFailAlloc_2277_; 
v_reuseFailAlloc_2277_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2277_, 0, v___x_2273_);
lean_ctor_set(v_reuseFailAlloc_2277_, 1, v___y_2270_);
lean_ctor_set(v_reuseFailAlloc_2277_, 2, v_inlineAttr_x3f_2250_);
lean_ctor_set_uint8(v_reuseFailAlloc_2277_, sizeof(void*)*3, v_recursive_2249_);
v___x_2275_ = v_reuseFailAlloc_2277_;
goto v_reusejp_2274_;
}
v_reusejp_2274_:
{
uint8_t v_tag_2276_; 
v_tag_2276_ = 0;
struct lean_results_1 _res = {v___x_2275_, v_tag_2276_};
return _res;
}
}
}
else
{
uint8_t v_tag_2279_; 
lean_dec(v___y_2266_);
lean_dec(v___y_2262_);
lean_del_object(v___x_2260_);
lean_dec(v_levelParams_2255_);
lean_dec(v_name_2254_);
lean_del_object(v___x_2252_);
lean_dec(v_inlineAttr_x3f_2250_);
v_tag_2279_ = 1;
struct lean_results_1 _res = {v___y_2270_, v_tag_2279_};
return _res;
}
}
else
{
uint8_t v_tag_2280_; 
lean_dec(v___y_2262_);
lean_del_object(v___x_2260_);
lean_dec(v_levelParams_2255_);
lean_dec(v_name_2254_);
lean_del_object(v___x_2252_);
lean_dec(v_inlineAttr_x3f_2250_);
lean_dec_ref(v_value_2248_);
v_tag_2280_ = 1;
struct lean_results_1 _res = {v___y_2266_, v_tag_2280_};
return _res;
}
}
else
{
uint8_t v_tag_2281_; 
lean_del_object(v___x_2260_);
lean_dec_ref(v_params_2257_);
lean_dec(v_levelParams_2255_);
lean_dec(v_name_2254_);
lean_del_object(v___x_2252_);
lean_dec(v_inlineAttr_x3f_2250_);
lean_dec_ref(v_value_2248_);
v_tag_2281_ = 1;
struct lean_results_1 _res = {v___y_2262_, v_tag_2281_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go___boxed(lean_object* v_pu_2284_, lean_object* v_decl_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_){
_start:
{
uint8_t v_pu_boxed_2293_; uint8_t v_a_boxed_2294_; lean_object* v_res_2295_; 
v_pu_boxed_2293_ = lean_unbox(v_pu_2284_);
v_a_boxed_2294_ = lean_unbox(v_a_2286_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go(v_pu_boxed_2293_, v_decl_2285_, v_a_boxed_2294_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_);
v_res_2295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2295_, 0, _res.v0);
}
lean_dec(v_a_2291_);
lean_dec_ref(v_a_2290_);
lean_dec(v_a_2289_);
lean_dec_ref(v_a_2288_);
lean_dec(v_a_2287_);
return v_res_2295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_internalize(uint8_t v_pu_2296_, lean_object* v_decl_2297_, lean_object* v_s_2298_, uint8_t v_uniqueIdents_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_){
_start:
{
lean_object* v___x_2305_; lean_object* v___y_2306_; uint8_t v___y_2307_; 
v___x_2305_ = lean_st_mk_ref(v_s_2298_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Internalize_0__Lean_Compiler_LCNF_Decl_internalize_go(v_pu_2296_, v_decl_2297_, v_uniqueIdents_2299_, v___x_2305_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_);
v___y_2306_ = _res.v0;
v___y_2307_ = _res.v1;
}
if (v___y_2307_ == 0)
{
lean_object* v___x_2308_; uint8_t v_tag_2309_; 
v___x_2308_ = lean_st_ref_get(v___x_2305_);
lean_dec(v___x_2305_);
lean_dec(v___x_2308_);
v_tag_2309_ = 0;
struct lean_results_1 _res = {v___y_2306_, v_tag_2309_};
return _res;
}
else
{
lean_dec(v___x_2305_);
struct lean_results_1 _res = {v___y_2306_, v___y_2307_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_internalize___boxed(lean_object* v_pu_2310_, lean_object* v_decl_2311_, lean_object* v_s_2312_, lean_object* v_uniqueIdents_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_){
_start:
{
uint8_t v_pu_boxed_2319_; uint8_t v_uniqueIdents_boxed_2320_; lean_object* v_res_2321_; 
v_pu_boxed_2319_ = lean_unbox(v_pu_2310_);
v_uniqueIdents_boxed_2320_ = lean_unbox(v_uniqueIdents_2313_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_internalize(v_pu_boxed_2319_, v_decl_2311_, v_s_2312_, v_uniqueIdents_boxed_2320_, v_a_2314_, v_a_2315_, v_a_2316_, v_a_2317_);
v_res_2321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2321_, 0, _res.v0);
}
lean_dec(v_a_2317_);
lean_dec_ref(v_a_2316_);
lean_dec(v_a_2315_);
lean_dec_ref(v_a_2314_);
return v_res_2321_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2322_ = lean_box(0);
v___x_2323_ = lean_unsigned_to_nat(16u);
v___x_2324_ = lean_mk_array(v___x_2323_, v___x_2322_);
return v___x_2324_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; 
v___x_2325_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__0);
v___x_2326_ = lean_unsigned_to_nat(0u);
v___x_2327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2327_, 0, v___x_2326_);
lean_ctor_set(v___x_2327_, 1, v___x_2325_);
return v___x_2327_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0(uint8_t v_pu_2328_, size_t v_sz_2329_, size_t v_i_2330_, lean_object* v_bs_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_){
_start:
{
uint8_t v___x_2337_; 
v___x_2337_ = lean_usize_dec_lt(v_i_2330_, v_sz_2329_);
if (v___x_2337_ == 0)
{
uint8_t v_tag_2338_; 
v_tag_2338_ = 0;
struct lean_results_1 _res = {v_bs_2331_, v_tag_2338_};
return _res;
}
else
{
lean_object* v_v_2339_; lean_object* v___x_2340_; lean_object* v_bs_x27_2341_; lean_object* v___x_2342_; lean_object* v_lctx_2343_; lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2362_; 
v_v_2339_ = lean_array_uget(v_bs_2331_, v_i_2330_);
v___x_2340_ = lean_unsigned_to_nat(0u);
v_bs_x27_2341_ = lean_array_uset(v_bs_2331_, v_i_2330_, v___x_2340_);
v___x_2342_ = lean_st_ref_take(v___y_2333_);
v_lctx_2343_ = lean_ctor_get(v___x_2342_, 0);
v_isSharedCheck_2362_ = !lean_is_exclusive(v___x_2342_);
if (v_isSharedCheck_2362_ == 0)
{
lean_object* v_unused_2363_; 
v_unused_2363_ = lean_ctor_get(v___x_2342_, 1);
lean_dec(v_unused_2363_);
v___x_2345_ = v___x_2342_;
v_isShared_2346_ = v_isSharedCheck_2362_;
goto v_resetjp_2344_;
}
else
{
lean_inc(v_lctx_2343_);
lean_dec(v___x_2342_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2362_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v___x_2347_; lean_object* v___x_2349_; 
v___x_2347_ = lean_unsigned_to_nat(1u);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 1, v___x_2347_);
v___x_2349_ = v___x_2345_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v_lctx_2343_);
lean_ctor_set(v_reuseFailAlloc_2361_, 1, v___x_2347_);
v___x_2349_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
lean_object* v___x_2350_; lean_object* v___x_2351_; uint8_t v___x_2352_; lean_object* v___y_2353_; uint8_t v___y_2354_; 
v___x_2350_ = lean_st_ref_put(v___y_2333_, v___x_2349_);
v___x_2351_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1);
v___x_2352_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_internalize(v_pu_2328_, v_v_2339_, v___x_2351_, v___x_2352_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_);
v___y_2353_ = _res.v0;
v___y_2354_ = _res.v1;
}
if (v___y_2354_ == 0)
{
size_t v___x_2355_; size_t v___x_2356_; lean_object* v___x_2357_; 
v___x_2355_ = ((size_t)1ULL);
v___x_2356_ = lean_usize_add(v_i_2330_, v___x_2355_);
v___x_2357_ = lean_array_uset(v_bs_x27_2341_, v_i_2330_, v___y_2353_);
v_i_2330_ = v___x_2356_;
v_bs_2331_ = v___x_2357_;
goto _start;
}
else
{
uint8_t v_tag_2360_; 
lean_dec_ref(v_bs_x27_2341_);
v_tag_2360_ = 1;
struct lean_results_1 _res = {v___y_2353_, v_tag_2360_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___boxed(lean_object* v_pu_2364_, lean_object* v_sz_2365_, lean_object* v_i_2366_, lean_object* v_bs_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_){
_start:
{
uint8_t v_pu_boxed_2373_; size_t v_sz_boxed_2374_; size_t v_i_boxed_2375_; lean_object* v_res_2376_; 
v_pu_boxed_2373_ = lean_unbox(v_pu_2364_);
v_sz_boxed_2374_ = lean_unbox_usize(v_sz_2365_);
lean_dec(v_sz_2365_);
v_i_boxed_2375_ = lean_unbox_usize(v_i_2366_);
lean_dec(v_i_2366_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0(v_pu_boxed_2373_, v_sz_boxed_2374_, v_i_boxed_2375_, v_bs_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
v_res_2376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2376_, 0, _res.v0);
}
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec(v___y_2369_);
lean_dec_ref(v___y_2368_);
return v_res_2376_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_cleanup___closed__0(void){
_start:
{
lean_object* v___x_2377_; lean_object* v___x_2378_; 
v___x_2377_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1);
v___x_2378_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2378_, 0, v___x_2377_);
lean_ctor_set(v___x_2378_, 1, v___x_2377_);
lean_ctor_set(v___x_2378_, 2, v___x_2377_);
lean_ctor_set(v___x_2378_, 3, v___x_2377_);
lean_ctor_set(v___x_2378_, 4, v___x_2377_);
lean_ctor_set(v___x_2378_, 5, v___x_2377_);
return v___x_2378_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_cleanup___closed__1(void){
_start:
{
lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2379_ = lean_unsigned_to_nat(1u);
v___x_2380_ = lean_obj_once(&l_Lean_Compiler_LCNF_cleanup___closed__0, &l_Lean_Compiler_LCNF_cleanup___closed__0_once, _init_l_Lean_Compiler_LCNF_cleanup___closed__0);
v___x_2381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2380_);
lean_ctor_set(v___x_2381_, 1, v___x_2379_);
return v___x_2381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_cleanup(uint8_t v_pu_2382_, lean_object* v_decl_2383_, lean_object* v_a_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_){
_start:
{
lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; size_t v_sz_2392_; size_t v___x_2393_; 
v___x_2389_ = lean_st_ref_take(v_a_2385_);
lean_dec(v___x_2389_);
v___x_2390_ = lean_obj_once(&l_Lean_Compiler_LCNF_cleanup___closed__1, &l_Lean_Compiler_LCNF_cleanup___closed__1_once, _init_l_Lean_Compiler_LCNF_cleanup___closed__1);
v___x_2391_ = lean_st_ref_put(v_a_2385_, v___x_2390_);
v_sz_2392_ = lean_array_size(v_decl_2383_);
v___x_2393_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0(v_pu_2382_, v_sz_2392_, v___x_2393_, v_decl_2383_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cleanup___boxed(lean_object* v_pu_2396_, lean_object* v_decl_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_){
_start:
{
uint8_t v_pu_boxed_2403_; lean_object* v_res_2404_; 
v_pu_boxed_2403_ = lean_unbox(v_pu_2396_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_cleanup(v_pu_boxed_2403_, v_decl_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
v_res_2404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2404_, 0, _res.v0);
}
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
lean_dec(v_a_2399_);
lean_dec_ref(v_a_2398_);
return v_res_2404_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normalizeFVarIds___lam__0(lean_object* v_a_2405_, lean_object* v_ngen_2406_, lean_object* v_a_x3f_2407_){
_start:
{
lean_object* v___x_2409_; lean_object* v_env_2410_; lean_object* v_nextMacroScope_2411_; lean_object* v_auxDeclNGen_2412_; lean_object* v_traceState_2413_; lean_object* v_cache_2414_; lean_object* v_recordedDeps_2415_; lean_object* v_messages_2416_; lean_object* v_infoState_2417_; lean_object* v_snapshotTasks_2418_; lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2428_; 
v___x_2409_ = lean_st_ref_take(v_a_2405_);
v_env_2410_ = lean_ctor_get(v___x_2409_, 0);
v_nextMacroScope_2411_ = lean_ctor_get(v___x_2409_, 1);
v_auxDeclNGen_2412_ = lean_ctor_get(v___x_2409_, 3);
v_traceState_2413_ = lean_ctor_get(v___x_2409_, 4);
v_cache_2414_ = lean_ctor_get(v___x_2409_, 5);
v_recordedDeps_2415_ = lean_ctor_get(v___x_2409_, 6);
v_messages_2416_ = lean_ctor_get(v___x_2409_, 7);
v_infoState_2417_ = lean_ctor_get(v___x_2409_, 8);
v_snapshotTasks_2418_ = lean_ctor_get(v___x_2409_, 9);
v_isSharedCheck_2428_ = !lean_is_exclusive(v___x_2409_);
if (v_isSharedCheck_2428_ == 0)
{
lean_object* v_unused_2429_; 
v_unused_2429_ = lean_ctor_get(v___x_2409_, 2);
lean_dec(v_unused_2429_);
v___x_2420_ = v___x_2409_;
v_isShared_2421_ = v_isSharedCheck_2428_;
goto v_resetjp_2419_;
}
else
{
lean_inc(v_snapshotTasks_2418_);
lean_inc(v_infoState_2417_);
lean_inc(v_messages_2416_);
lean_inc(v_recordedDeps_2415_);
lean_inc(v_cache_2414_);
lean_inc(v_traceState_2413_);
lean_inc(v_auxDeclNGen_2412_);
lean_inc(v_nextMacroScope_2411_);
lean_inc(v_env_2410_);
lean_dec(v___x_2409_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2428_;
goto v_resetjp_2419_;
}
v_resetjp_2419_:
{
lean_object* v___x_2422_; lean_object* v___x_2424_; 
v___x_2422_ = lean_box(0);
if (v_isShared_2421_ == 0)
{
lean_ctor_set(v___x_2420_, 2, v_ngen_2406_);
v___x_2424_ = v___x_2420_;
goto v_reusejp_2423_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v_env_2410_);
lean_ctor_set(v_reuseFailAlloc_2427_, 1, v_nextMacroScope_2411_);
lean_ctor_set(v_reuseFailAlloc_2427_, 2, v_ngen_2406_);
lean_ctor_set(v_reuseFailAlloc_2427_, 3, v_auxDeclNGen_2412_);
lean_ctor_set(v_reuseFailAlloc_2427_, 4, v_traceState_2413_);
lean_ctor_set(v_reuseFailAlloc_2427_, 5, v_cache_2414_);
lean_ctor_set(v_reuseFailAlloc_2427_, 6, v_recordedDeps_2415_);
lean_ctor_set(v_reuseFailAlloc_2427_, 7, v_messages_2416_);
lean_ctor_set(v_reuseFailAlloc_2427_, 8, v_infoState_2417_);
lean_ctor_set(v_reuseFailAlloc_2427_, 9, v_snapshotTasks_2418_);
v___x_2424_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2423_;
}
v_reusejp_2423_:
{
lean_object* v___x_2425_; uint8_t v_tag_2426_; 
v___x_2425_ = lean_st_ref_put(v_a_2405_, v___x_2424_);
v_tag_2426_ = 0;
struct lean_results_1 _res = {v___x_2422_, v_tag_2426_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normalizeFVarIds___lam__0___boxed(lean_object* v_a_2430_, lean_object* v_ngen_2431_, lean_object* v_a_x3f_2432_, lean_object* v___y_2433_){
_start:
{
lean_object* v_res_2434_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normalizeFVarIds___lam__0(v_a_2430_, v_ngen_2431_, v_a_x3f_2432_);
v_res_2434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2434_, 0, _res.v0);
}
lean_dec(v_a_x3f_2432_);
lean_dec(v_a_2430_);
return v_res_2434_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normalizeFVarIds(uint8_t v_pu_2441_, lean_object* v_decl_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_){
_start:
{
lean_object* v___x_2446_; lean_object* v_ngen_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v_env_2450_; lean_object* v_nextMacroScope_2451_; lean_object* v_auxDeclNGen_2452_; lean_object* v_traceState_2453_; lean_object* v_cache_2454_; lean_object* v_recordedDeps_2455_; lean_object* v_messages_2456_; lean_object* v_infoState_2457_; lean_object* v_snapshotTasks_2458_; lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2483_; 
v___x_2446_ = lean_st_ref_get(v_a_2444_);
v_ngen_2447_ = lean_ctor_get(v___x_2446_, 2);
lean_inc_ref(v_ngen_2447_);
lean_dec(v___x_2446_);
v___x_2448_ = ((lean_object*)(l_Lean_Compiler_LCNF_normalizeFVarIds___closed__2));
v___x_2449_ = lean_st_ref_take(v_a_2444_);
v_env_2450_ = lean_ctor_get(v___x_2449_, 0);
v_nextMacroScope_2451_ = lean_ctor_get(v___x_2449_, 1);
v_auxDeclNGen_2452_ = lean_ctor_get(v___x_2449_, 3);
v_traceState_2453_ = lean_ctor_get(v___x_2449_, 4);
v_cache_2454_ = lean_ctor_get(v___x_2449_, 5);
v_recordedDeps_2455_ = lean_ctor_get(v___x_2449_, 6);
v_messages_2456_ = lean_ctor_get(v___x_2449_, 7);
v_infoState_2457_ = lean_ctor_get(v___x_2449_, 8);
v_snapshotTasks_2458_ = lean_ctor_get(v___x_2449_, 9);
v_isSharedCheck_2483_ = !lean_is_exclusive(v___x_2449_);
if (v_isSharedCheck_2483_ == 0)
{
lean_object* v_unused_2484_; 
v_unused_2484_ = lean_ctor_get(v___x_2449_, 2);
lean_dec(v_unused_2484_);
v___x_2460_ = v___x_2449_;
v_isShared_2461_ = v_isSharedCheck_2483_;
goto v_resetjp_2459_;
}
else
{
lean_inc(v_snapshotTasks_2458_);
lean_inc(v_infoState_2457_);
lean_inc(v_messages_2456_);
lean_inc(v_recordedDeps_2455_);
lean_inc(v_cache_2454_);
lean_inc(v_traceState_2453_);
lean_inc(v_auxDeclNGen_2452_);
lean_inc(v_nextMacroScope_2451_);
lean_inc(v_env_2450_);
lean_dec(v___x_2449_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2483_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v___x_2463_; 
if (v_isShared_2461_ == 0)
{
lean_ctor_set(v___x_2460_, 2, v___x_2448_);
v___x_2463_ = v___x_2460_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2482_; 
v_reuseFailAlloc_2482_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2482_, 0, v_env_2450_);
lean_ctor_set(v_reuseFailAlloc_2482_, 1, v_nextMacroScope_2451_);
lean_ctor_set(v_reuseFailAlloc_2482_, 2, v___x_2448_);
lean_ctor_set(v_reuseFailAlloc_2482_, 3, v_auxDeclNGen_2452_);
lean_ctor_set(v_reuseFailAlloc_2482_, 4, v_traceState_2453_);
lean_ctor_set(v_reuseFailAlloc_2482_, 5, v_cache_2454_);
lean_ctor_set(v_reuseFailAlloc_2482_, 6, v_recordedDeps_2455_);
lean_ctor_set(v_reuseFailAlloc_2482_, 7, v_messages_2456_);
lean_ctor_set(v_reuseFailAlloc_2482_, 8, v_infoState_2457_);
lean_ctor_set(v_reuseFailAlloc_2482_, 9, v_snapshotTasks_2458_);
v___x_2463_ = v_reuseFailAlloc_2482_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
lean_object* v___x_2464_; lean_object* v___x_2465_; uint8_t v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; uint8_t v___x_2471_; lean_object* v___y_2472_; uint8_t v___y_2473_; 
v___x_2464_ = lean_st_ref_put(v_a_2444_, v___x_2463_);
v___x_2465_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_cleanup_spec__0___closed__1);
v___x_2466_ = 0;
v___x_2467_ = lean_box(v_pu_2441_);
v___x_2468_ = lean_box(v___x_2466_);
v___x_2469_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_internalize___boxed), 9, 4);
lean_closure_set(v___x_2469_, 0, v___x_2467_);
lean_closure_set(v___x_2469_, 1, v_decl_2442_);
lean_closure_set(v___x_2469_, 2, v___x_2465_);
lean_closure_set(v___x_2469_, 3, v___x_2468_);
v___x_2470_ = lean_obj_once(&l_Lean_Compiler_LCNF_cleanup___closed__1, &l_Lean_Compiler_LCNF_cleanup___closed__1_once, _init_l_Lean_Compiler_LCNF_cleanup___closed__1);
v___x_2471_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CompilerM_run___redArg(v___x_2469_, v___x_2470_, v___x_2471_, v_a_2443_, v_a_2444_);
v___y_2472_ = _res.v0;
v___y_2473_ = _res.v1;
}
if (v___y_2473_ == 0)
{
lean_object* v___x_2474_; lean_object* v___y_2475_; uint8_t v___y_2476_; uint8_t v_tag_2477_; 
lean_inc(v___y_2472_);
v___x_2474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2474_, 0, v___y_2472_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normalizeFVarIds___lam__0(v_a_2444_, v_ngen_2447_, v___x_2474_);
v___y_2475_ = _res.v0;
v___y_2476_ = _res.v1;
}
lean_dec_ref_known(v___x_2474_, 1);
lean_dec(v___y_2475_);
v_tag_2477_ = 0;
struct lean_results_1 _res = {v___y_2472_, v_tag_2477_};
return _res;
}
else
{
lean_object* v___x_2478_; lean_object* v___y_2479_; uint8_t v___y_2480_; uint8_t v_tag_2481_; 
v___x_2478_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normalizeFVarIds___lam__0(v_a_2444_, v_ngen_2447_, v___x_2478_);
v___y_2479_ = _res.v0;
v___y_2480_ = _res.v1;
}
lean_dec(v___y_2479_);
v_tag_2481_ = 1;
struct lean_results_1 _res = {v___y_2472_, v_tag_2481_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normalizeFVarIds___boxed(lean_object* v_pu_2485_, lean_object* v_decl_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_){
_start:
{
uint8_t v_pu_boxed_2490_; lean_object* v_res_2491_; 
v_pu_boxed_2490_ = lean_unbox(v_pu_2485_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normalizeFVarIds(v_pu_boxed_2490_, v_decl_2486_, v_a_2487_, v_a_2488_);
v_res_2491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2491_, 0, _res.v0);
}
lean_dec(v_a_2488_);
lean_dec_ref(v_a_2487_);
return v_res_2491_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Bind(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Bind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Bind(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Bind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Internalize(builtin);
}
#ifdef __cplusplus
}
#endif
