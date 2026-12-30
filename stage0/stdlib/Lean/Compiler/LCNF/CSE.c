// Lean compiler output
// Module: Lean.Compiler.LCNF.CSE
// Imports: public import Lean.Compiler.LCNF.ToExpr public import Lean.Compiler.LCNF.PassManager public import Lean.Compiler.NeverExtractAttr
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_hasNeverExtractAttribute(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(uint8_t, lean_object*, uint8_t, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(uint8_t, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LetValue_toExpr(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t, lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Compiler_LCNF_FunDecl_toExpr(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg(lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(uint8_t, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Compiler_LCNF_mkReturnErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_instInhabitedPass;
lean_object* l_Lean_Compiler_LCNF_Phase_withPurityCheck___redArg(lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_Expr_eqv___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_hash___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_liftIOCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__1;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__3_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__5_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__6_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__7_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__8_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_liftIOCore___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__9_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftBaseIOEIO___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__10_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_IO_instMonadLiftSTRealWorldBaseIO___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__11_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__12 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__12_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__12_value),((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__11_value)} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__13 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__13_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__13_value),((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__10_value)} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__14 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__14_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__14_value),((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__9_value)} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__15 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__15_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__15_value),((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__8_value)} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__16 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__16_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__16_value),((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__7_value)} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__17 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__17_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_get___boxed, .m_arity = 5, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__17_value)} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__18 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__18_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_getSubst___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_getSubst___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_getSubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_getSubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_eqv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_addEntry___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_addEntry___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_addEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_addEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_withNewScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_withNewScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_withNewScope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_replaceLet___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_replaceLet___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_replaceLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_replaceLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_replaceFun___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_replaceFun___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_replaceFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_replaceFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_hasNeverExtract___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_hasNeverExtract___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_hasNeverExtract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_hasNeverExtract___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5___redArg(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Code_cse___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Code_cse___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_Code_cse___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Code_cse___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_Code_cse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Code_cse___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_Code_cse___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Code_cse___closed__3;
static lean_once_cell_t l_Lean_Compiler_LCNF_Code_cse___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Code_cse___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_cse(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_cse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_cse___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_cse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_cse(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_cse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_cse___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "cse"};
static const lean_object* l_Lean_Compiler_LCNF_cse___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_cse___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_cse___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_cse___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 49, 41, 139, 179, 196, 98, 180)}};
static const lean_object* l_Lean_Compiler_LCNF_cse___lam__0___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_cse___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cse___lam__0(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cse(uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cse___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_cse___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 157, 206, 101, 61, 42, 158, 65)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "CSE"};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(133, 241, 162, 70, 52, 204, 58, 196)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(80, 145, 243, 57, 198, 247, 31, 201)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(41, 218, 202, 84, 172, 168, 56, 40)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(247, 149, 188, 74, 23, 157, 6, 80)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(74, 84, 48, 37, 32, 47, 255, 126)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(15, 132, 28, 179, 158, 97, 118, 4)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(122, 189, 198, 10, 231, 174, 147, 87)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(155, 200, 81, 146, 37, 229, 50, 233)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(157, 172, 166, 12, 2, 139, 250, 210)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(104, 77, 241, 237, 129, 174, 13, 226)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 219, 168, 59, 126, 239, 35, 28)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)(((size_t)(527537415) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(88, 198, 142, 231, 46, 91, 164, 15)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(31, 231, 117, 212, 69, 228, 211, 198)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 204, 244, 99, 77, 146, 130, 118)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(82, 70, 16, 107, 153, 37, 132, 83)}};
static const lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___lam__0(lean_object* v_____do__lift_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v_subst_8_; uint8_t v_tag_9_; 
v_subst_8_ = lean_ctor_get(v_____do__lift_1_, 1);
v_tag_9_ = 0;
lean_inc_ref(v_subst_8_);
struct lean_results_1 _res = {v_subst_8_, v_tag_9_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___lam__0___boxed(lean_object* v_____do__lift_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_){
_start:
{
lean_object* v_res_17_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___lam__0(v_____do__lift_10_, v___y_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
v_res_17_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_17_, 0, _res.v0);
}
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
lean_dec(v___y_13_);
lean_dec_ref(v___y_12_);
lean_dec(v___y_11_);
lean_dec_ref(v_____do__lift_10_);
return v_res_17_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__0(void){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = l_instMonadEIO___redArg();
return v___x_18_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__1(void){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_19_ = lean_obj_once(&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__0, &l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__0_once, _init_l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__0);
v___x_20_ = l_StateRefT_x27_instMonad___redArg(v___x_19_);
return v___x_20_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse(void){
_start:
{
lean_object* v___x_49_; lean_object* v_toApplicative_50_; lean_object* v_toFunctor_51_; lean_object* v_toSeq_52_; lean_object* v_toSeqLeft_53_; lean_object* v_toSeqRight_54_; lean_object* v___f_55_; lean_object* v___f_56_; lean_object* v___f_57_; lean_object* v___f_58_; lean_object* v___x_59_; lean_object* v___f_60_; lean_object* v___f_61_; lean_object* v___f_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v_toApplicative_66_; lean_object* v___x_68_; uint8_t v_isShared_69_; uint8_t v_isSharedCheck_96_; 
v___x_49_ = lean_obj_once(&l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__1, &l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__1_once, _init_l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__1);
v_toApplicative_50_ = lean_ctor_get(v___x_49_, 0);
v_toFunctor_51_ = lean_ctor_get(v_toApplicative_50_, 0);
v_toSeq_52_ = lean_ctor_get(v_toApplicative_50_, 2);
v_toSeqLeft_53_ = lean_ctor_get(v_toApplicative_50_, 3);
v_toSeqRight_54_ = lean_ctor_get(v_toApplicative_50_, 4);
v___f_55_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__2));
v___f_56_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__3));
lean_inc_ref_n(v_toFunctor_51_, 2);
v___f_57_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_57_, 0, v_toFunctor_51_);
v___f_58_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_58_, 0, v_toFunctor_51_);
v___x_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_59_, 0, v___f_57_);
lean_ctor_set(v___x_59_, 1, v___f_58_);
lean_inc(v_toSeqRight_54_);
v___f_60_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_60_, 0, v_toSeqRight_54_);
lean_inc(v_toSeqLeft_53_);
v___f_61_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_61_, 0, v_toSeqLeft_53_);
lean_inc(v_toSeq_52_);
v___f_62_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_62_, 0, v_toSeq_52_);
v___x_63_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_63_, 0, v___x_59_);
lean_ctor_set(v___x_63_, 1, v___f_55_);
lean_ctor_set(v___x_63_, 2, v___f_62_);
lean_ctor_set(v___x_63_, 3, v___f_61_);
lean_ctor_set(v___x_63_, 4, v___f_60_);
v___x_64_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v___f_56_);
v___x_65_ = l_StateRefT_x27_instMonad___redArg(v___x_64_);
v_toApplicative_66_ = lean_ctor_get(v___x_65_, 0);
v_isSharedCheck_96_ = !lean_is_exclusive(v___x_65_);
if (v_isSharedCheck_96_ == 0)
{
lean_object* v_unused_97_; 
v_unused_97_ = lean_ctor_get(v___x_65_, 1);
lean_dec(v_unused_97_);
v___x_68_ = v___x_65_;
v_isShared_69_ = v_isSharedCheck_96_;
goto v_resetjp_67_;
}
else
{
lean_inc(v_toApplicative_66_);
lean_dec(v___x_65_);
v___x_68_ = lean_box(0);
v_isShared_69_ = v_isSharedCheck_96_;
goto v_resetjp_67_;
}
v_resetjp_67_:
{
lean_object* v_toFunctor_70_; lean_object* v_toSeq_71_; lean_object* v_toSeqLeft_72_; lean_object* v_toSeqRight_73_; lean_object* v___x_75_; uint8_t v_isShared_76_; uint8_t v_isSharedCheck_94_; 
v_toFunctor_70_ = lean_ctor_get(v_toApplicative_66_, 0);
v_toSeq_71_ = lean_ctor_get(v_toApplicative_66_, 2);
v_toSeqLeft_72_ = lean_ctor_get(v_toApplicative_66_, 3);
v_toSeqRight_73_ = lean_ctor_get(v_toApplicative_66_, 4);
v_isSharedCheck_94_ = !lean_is_exclusive(v_toApplicative_66_);
if (v_isSharedCheck_94_ == 0)
{
lean_object* v_unused_95_; 
v_unused_95_ = lean_ctor_get(v_toApplicative_66_, 1);
lean_dec(v_unused_95_);
v___x_75_ = v_toApplicative_66_;
v_isShared_76_ = v_isSharedCheck_94_;
goto v_resetjp_74_;
}
else
{
lean_inc(v_toSeqRight_73_);
lean_inc(v_toSeqLeft_72_);
lean_inc(v_toSeq_71_);
lean_inc(v_toFunctor_70_);
lean_dec(v_toApplicative_66_);
v___x_75_ = lean_box(0);
v_isShared_76_ = v_isSharedCheck_94_;
goto v_resetjp_74_;
}
v_resetjp_74_:
{
lean_object* v___f_77_; lean_object* v___f_78_; lean_object* v___f_79_; lean_object* v___f_80_; lean_object* v___f_81_; lean_object* v___x_82_; lean_object* v___f_83_; lean_object* v___f_84_; lean_object* v___f_85_; lean_object* v___x_87_; 
v___f_77_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__4));
v___f_78_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__5));
v___f_79_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__6));
lean_inc_ref(v_toFunctor_70_);
v___f_80_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_80_, 0, v_toFunctor_70_);
v___f_81_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_81_, 0, v_toFunctor_70_);
v___x_82_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_82_, 0, v___f_80_);
lean_ctor_set(v___x_82_, 1, v___f_81_);
v___f_83_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_83_, 0, v_toSeqRight_73_);
v___f_84_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_84_, 0, v_toSeqLeft_72_);
v___f_85_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_85_, 0, v_toSeq_71_);
if (v_isShared_76_ == 0)
{
lean_ctor_set(v___x_75_, 4, v___f_83_);
lean_ctor_set(v___x_75_, 3, v___f_84_);
lean_ctor_set(v___x_75_, 2, v___f_85_);
lean_ctor_set(v___x_75_, 1, v___f_78_);
lean_ctor_set(v___x_75_, 0, v___x_82_);
v___x_87_ = v___x_75_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v___x_82_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v___f_78_);
lean_ctor_set(v_reuseFailAlloc_93_, 2, v___f_85_);
lean_ctor_set(v_reuseFailAlloc_93_, 3, v___f_84_);
lean_ctor_set(v_reuseFailAlloc_93_, 4, v___f_83_);
v___x_87_ = v_reuseFailAlloc_93_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
lean_object* v___x_89_; 
if (v_isShared_69_ == 0)
{
lean_ctor_set(v___x_68_, 1, v___f_79_);
lean_ctor_set(v___x_68_, 0, v___x_87_);
v___x_89_ = v___x_68_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v___x_87_);
lean_ctor_set(v_reuseFailAlloc_92_, 1, v___f_79_);
v___x_89_ = v_reuseFailAlloc_92_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse___closed__18));
v___x_91_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_91_, 0, lean_box(0));
lean_closure_set(v___x_91_, 1, lean_box(0));
lean_closure_set(v___x_91_, 2, v___x_89_);
lean_closure_set(v___x_91_, 3, lean_box(0));
lean_closure_set(v___x_91_, 4, lean_box(0));
lean_closure_set(v___x_91_, 5, v___x_90_);
lean_closure_set(v___x_91_, 6, v___f_77_);
return v___x_91_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___lam__0(lean_object* v_f_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
lean_object* v___x_105_; lean_object* v_map_106_; lean_object* v_subst_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_118_; 
v___x_105_ = lean_st_ref_take(v___y_99_);
v_map_106_ = lean_ctor_get(v___x_105_, 0);
v_subst_107_ = lean_ctor_get(v___x_105_, 1);
v_isSharedCheck_118_ = !lean_is_exclusive(v___x_105_);
if (v_isSharedCheck_118_ == 0)
{
v___x_109_ = v___x_105_;
v_isShared_110_ = v_isSharedCheck_118_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_subst_107_);
lean_inc(v_map_106_);
lean_dec(v___x_105_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_118_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_114_; 
v___x_111_ = lean_box(0);
v___x_112_ = lean_apply_1(v_f_98_, v_subst_107_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 1, v___x_112_);
v___x_114_ = v___x_109_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v_map_106_);
lean_ctor_set(v_reuseFailAlloc_117_, 1, v___x_112_);
v___x_114_ = v_reuseFailAlloc_117_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
lean_object* v___x_115_; uint8_t v_tag_116_; 
v___x_115_ = lean_st_ref_put(v___y_99_, v___x_114_);
v_tag_116_ = 0;
struct lean_results_1 _res = {v___x_111_, v_tag_116_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___lam__0___boxed(lean_object* v_f_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v_res_126_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstStateMPure___lam__0(v_f_119_, v___y_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_);
v_res_126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_126_, 0, _res.v0);
}
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
lean_dec(v___y_122_);
lean_dec_ref(v___y_121_);
lean_dec(v___y_120_);
return v_res_126_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_getSubst___redArg(lean_object* v_a_129_){
_start:
{
lean_object* v___x_131_; lean_object* v_subst_132_; uint8_t v_tag_133_; 
v___x_131_ = lean_st_ref_get(v_a_129_);
v_subst_132_ = lean_ctor_get(v___x_131_, 1);
lean_inc_ref(v_subst_132_);
lean_dec(v___x_131_);
v_tag_133_ = 0;
struct lean_results_1 _res = {v_subst_132_, v_tag_133_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_getSubst___redArg___boxed(lean_object* v_a_134_, lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_getSubst___redArg(v_a_134_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec(v_a_134_);
return v_res_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_getSubst(lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v___x_143_; lean_object* v_subst_144_; uint8_t v_tag_145_; 
v___x_143_ = lean_st_ref_get(v_a_137_);
v_subst_144_ = lean_ctor_get(v___x_143_, 1);
lean_inc_ref(v_subst_144_);
lean_dec(v___x_143_);
v_tag_145_ = 0;
struct lean_results_1 _res = {v_subst_144_, v_tag_145_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_getSubst___boxed(lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v_res_152_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_getSubst(v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_);
v_res_152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_152_, 0, _res.v0);
}
lean_dec(v_a_150_);
lean_dec_ref(v_a_149_);
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
lean_dec(v_a_146_);
return v_res_152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_addEntry___redArg(lean_object* v_value_155_, lean_object* v_fvarId_156_, lean_object* v_a_157_){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v_map_162_; lean_object* v_subst_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_174_; 
v___x_159_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__0));
v___x_160_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__1));
v___x_161_ = lean_st_ref_take(v_a_157_);
v_map_162_ = lean_ctor_get(v___x_161_, 0);
v_subst_163_ = lean_ctor_get(v___x_161_, 1);
v_isSharedCheck_174_ = !lean_is_exclusive(v___x_161_);
if (v_isSharedCheck_174_ == 0)
{
v___x_165_ = v___x_161_;
v_isShared_166_ = v_isSharedCheck_174_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_subst_163_);
lean_inc(v_map_162_);
lean_dec(v___x_161_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_174_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_170_; 
v___x_167_ = lean_box(0);
v___x_168_ = l_Lean_PersistentHashMap_insert___redArg(v___x_159_, v___x_160_, v_map_162_, v_value_155_, v_fvarId_156_);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_168_);
v___x_170_ = v___x_165_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_168_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_subst_163_);
v___x_170_ = v_reuseFailAlloc_173_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_171_; uint8_t v_tag_172_; 
v___x_171_ = lean_st_ref_put(v_a_157_, v___x_170_);
v_tag_172_ = 0;
struct lean_results_1 _res = {v___x_167_, v_tag_172_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_addEntry___redArg___boxed(lean_object* v_value_175_, lean_object* v_fvarId_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_addEntry___redArg(v_value_175_, v_fvarId_176_, v_a_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v_a_177_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_addEntry(lean_object* v_value_180_, lean_object* v_fvarId_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v_map_191_; lean_object* v_subst_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_203_; 
v___x_188_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__0));
v___x_189_ = ((lean_object*)(l_Lean_Compiler_LCNF_CSE_addEntry___redArg___closed__1));
v___x_190_ = lean_st_ref_take(v_a_182_);
v_map_191_ = lean_ctor_get(v___x_190_, 0);
v_subst_192_ = lean_ctor_get(v___x_190_, 1);
v_isSharedCheck_203_ = !lean_is_exclusive(v___x_190_);
if (v_isSharedCheck_203_ == 0)
{
v___x_194_ = v___x_190_;
v_isShared_195_ = v_isSharedCheck_203_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_subst_192_);
lean_inc(v_map_191_);
lean_dec(v___x_190_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_203_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_196_ = lean_box(0);
v___x_197_ = l_Lean_PersistentHashMap_insert___redArg(v___x_188_, v___x_189_, v_map_191_, v_value_180_, v_fvarId_181_);
if (v_isShared_195_ == 0)
{
lean_ctor_set(v___x_194_, 0, v___x_197_);
v___x_199_ = v___x_194_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v_subst_192_);
v___x_199_ = v_reuseFailAlloc_202_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_200_; uint8_t v_tag_201_; 
v___x_200_ = lean_st_ref_put(v_a_182_, v___x_199_);
v_tag_201_ = 0;
struct lean_results_1 _res = {v___x_196_, v_tag_201_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_addEntry___boxed(lean_object* v_value_204_, lean_object* v_fvarId_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_){
_start:
{
lean_object* v_res_212_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_addEntry(v_value_204_, v_fvarId_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_);
v_res_212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_212_, 0, _res.v0);
}
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
lean_dec(v_a_206_);
return v_res_212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___lam__0(lean_object* v_a_213_, lean_object* v_map_214_, lean_object* v_a_x3f_215_){
_start:
{
lean_object* v___x_217_; lean_object* v_subst_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_228_; 
v___x_217_ = lean_st_ref_take(v_a_213_);
v_subst_218_ = lean_ctor_get(v___x_217_, 1);
v_isSharedCheck_228_ = !lean_is_exclusive(v___x_217_);
if (v_isSharedCheck_228_ == 0)
{
lean_object* v_unused_229_; 
v_unused_229_ = lean_ctor_get(v___x_217_, 0);
lean_dec(v_unused_229_);
v___x_220_ = v___x_217_;
v_isShared_221_ = v_isSharedCheck_228_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_subst_218_);
lean_dec(v___x_217_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_228_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_222_; lean_object* v___x_224_; 
v___x_222_ = lean_box(0);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 0, v_map_214_);
v___x_224_ = v___x_220_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v_map_214_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v_subst_218_);
v___x_224_ = v_reuseFailAlloc_227_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
lean_object* v___x_225_; uint8_t v_tag_226_; 
v___x_225_ = lean_st_ref_put(v_a_213_, v___x_224_);
v_tag_226_ = 0;
struct lean_results_1 _res = {v___x_222_, v_tag_226_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___lam__0___boxed(lean_object* v_a_230_, lean_object* v_map_231_, lean_object* v_a_x3f_232_, lean_object* v___y_233_){
_start:
{
lean_object* v_res_234_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___lam__0(v_a_230_, v_map_231_, v_a_x3f_232_);
v_res_234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_234_, 0, _res.v0);
}
lean_dec(v_a_x3f_232_);
lean_dec(v_a_230_);
return v_res_234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_withNewScope___redArg(lean_object* v_x_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_){
_start:
{
lean_object* v___x_242_; lean_object* v_map_243_; lean_object* v_r_244_; 
v___x_242_ = lean_st_ref_get(v_a_236_);
v_map_243_ = lean_ctor_get(v___x_242_, 0);
lean_inc_ref(v_map_243_);
lean_dec(v___x_242_);
lean_inc(v_a_240_);
lean_inc_ref(v_a_239_);
lean_inc(v_a_238_);
lean_inc_ref(v_a_237_);
lean_inc(v_a_236_);
v_r_244_ = lean_apply_6(v_x_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_, lean_box(0));
if (lean_ptr_tag(v_r_244_) == 0)
{
lean_object* v_a_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_255_; 
v_a_245_ = lean_ctor_get(v_r_244_, 0);
v_isSharedCheck_255_ = !lean_is_exclusive(v_r_244_);
if (v_isSharedCheck_255_ == 0)
{
v___x_247_ = v_r_244_;
v_isShared_248_ = v_isSharedCheck_255_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_a_245_);
lean_dec(v_r_244_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_255_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v___x_250_; 
lean_inc(v_a_245_);
if (v_isShared_248_ == 0)
{
lean_ctor_set_tag(v___x_247_, 1);
v___x_250_ = v___x_247_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_a_245_);
v___x_250_ = v_reuseFailAlloc_254_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
lean_object* v___y_251_; uint8_t v___y_252_; uint8_t v_tag_253_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___lam__0(v_a_236_, v_map_243_, v___x_250_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
lean_dec_ref(v___x_250_);
lean_dec(v___y_251_);
v_tag_253_ = 0;
struct lean_results_1 _res = {v_a_245_, v_tag_253_};
return _res;
}
}
}
else
{
lean_object* v_a_256_; lean_object* v___x_257_; lean_object* v___y_258_; uint8_t v___y_259_; uint8_t v_tag_260_; 
v_a_256_ = lean_ctor_get(v_r_244_, 0);
lean_inc(v_a_256_);
lean_dec_ref_known(v_r_244_, 1);
v___x_257_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___lam__0(v_a_236_, v_map_243_, v___x_257_);
v___y_258_ = _res.v0;
v___y_259_ = _res.v1;
}
lean_dec(v___y_258_);
v_tag_260_ = 1;
struct lean_results_1 _res = {v_a_256_, v_tag_260_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___boxed(lean_object* v_x_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_res_268_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_withNewScope___redArg(v_x_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_, v_a_266_);
v_res_268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_268_, 0, _res.v0);
}
lean_dec(v_a_266_);
lean_dec_ref(v_a_265_);
lean_dec(v_a_264_);
lean_dec_ref(v_a_263_);
lean_dec(v_a_262_);
return v_res_268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_withNewScope(lean_object* v_00_u03b1_269_, lean_object* v_x_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_){
_start:
{
lean_object* v___x_277_; lean_object* v_map_278_; lean_object* v_r_279_; 
v___x_277_ = lean_st_ref_get(v_a_271_);
v_map_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc_ref(v_map_278_);
lean_dec(v___x_277_);
lean_inc(v_a_275_);
lean_inc_ref(v_a_274_);
lean_inc(v_a_273_);
lean_inc_ref(v_a_272_);
lean_inc(v_a_271_);
v_r_279_ = lean_apply_6(v_x_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, lean_box(0));
if (lean_ptr_tag(v_r_279_) == 0)
{
lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_290_; 
v_a_280_ = lean_ctor_get(v_r_279_, 0);
v_isSharedCheck_290_ = !lean_is_exclusive(v_r_279_);
if (v_isSharedCheck_290_ == 0)
{
v___x_282_ = v_r_279_;
v_isShared_283_ = v_isSharedCheck_290_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_dec(v_r_279_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_290_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
lean_inc(v_a_280_);
if (v_isShared_283_ == 0)
{
lean_ctor_set_tag(v___x_282_, 1);
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v_a_280_);
v___x_285_ = v_reuseFailAlloc_289_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
lean_object* v___y_286_; uint8_t v___y_287_; uint8_t v_tag_288_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___lam__0(v_a_271_, v_map_278_, v___x_285_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
lean_dec_ref(v___x_285_);
lean_dec(v___y_286_);
v_tag_288_ = 0;
struct lean_results_1 _res = {v_a_280_, v_tag_288_};
return _res;
}
}
}
else
{
lean_object* v_a_291_; lean_object* v___x_292_; lean_object* v___y_293_; uint8_t v___y_294_; uint8_t v_tag_295_; 
v_a_291_ = lean_ctor_get(v_r_279_, 0);
lean_inc(v_a_291_);
lean_dec_ref_known(v_r_279_, 1);
v___x_292_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_withNewScope___redArg___lam__0(v_a_271_, v_map_278_, v___x_292_);
v___y_293_ = _res.v0;
v___y_294_ = _res.v1;
}
lean_dec(v___y_293_);
v_tag_295_ = 1;
struct lean_results_1 _res = {v_a_291_, v_tag_295_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_withNewScope___boxed(lean_object* v_00_u03b1_296_, lean_object* v_x_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_){
_start:
{
lean_object* v_res_304_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_withNewScope(v_00_u03b1_296_, v_x_297_, v_a_298_, v_a_299_, v_a_300_, v_a_301_, v_a_302_);
v_res_304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_304_, 0, _res.v0);
}
lean_dec(v_a_302_);
lean_dec_ref(v_a_301_);
lean_dec(v_a_300_);
lean_dec_ref(v_a_299_);
lean_dec(v_a_298_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_305_, lean_object* v_x_306_){
_start:
{
if (!lean_is_scalar(v_x_306_))
{
lean_object* v_key_307_; lean_object* v_value_308_; lean_object* v_tail_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_332_; 
v_key_307_ = lean_ctor_get(v_x_306_, 0);
v_value_308_ = lean_ctor_get(v_x_306_, 1);
v_tail_309_ = lean_ctor_get(v_x_306_, 2);
v_isSharedCheck_332_ = !lean_is_exclusive(v_x_306_);
if (v_isSharedCheck_332_ == 0)
{
v___x_311_ = v_x_306_;
v_isShared_312_ = v_isSharedCheck_332_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_tail_309_);
lean_inc(v_value_308_);
lean_inc(v_key_307_);
lean_dec(v_x_306_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_332_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_313_; uint64_t v___x_314_; uint64_t v___x_315_; uint64_t v___x_316_; uint64_t v_fold_317_; uint64_t v___x_318_; uint64_t v___x_319_; uint64_t v___x_320_; size_t v___x_321_; size_t v___x_322_; size_t v___x_323_; size_t v___x_324_; size_t v___x_325_; lean_object* v___x_326_; lean_object* v___x_328_; 
v___x_313_ = lean_array_get_size(v_x_305_);
v___x_314_ = l_Lean_instHashableFVarId_hash(v_key_307_);
v___x_315_ = 32ULL;
v___x_316_ = lean_uint64_shift_right(v___x_314_, v___x_315_);
v_fold_317_ = lean_uint64_xor(v___x_314_, v___x_316_);
v___x_318_ = 16ULL;
v___x_319_ = lean_uint64_shift_right(v_fold_317_, v___x_318_);
v___x_320_ = lean_uint64_xor(v_fold_317_, v___x_319_);
v___x_321_ = lean_uint64_to_usize(v___x_320_);
v___x_322_ = lean_usize_of_nat(v___x_313_);
v___x_323_ = ((size_t)1ULL);
v___x_324_ = lean_usize_sub(v___x_322_, v___x_323_);
v___x_325_ = lean_usize_land(v___x_321_, v___x_324_);
v___x_326_ = lean_array_uget_borrowed(v_x_305_, v___x_325_);
lean_inc(v___x_326_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 2, v___x_326_);
v___x_328_ = v___x_311_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_key_307_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v_value_308_);
lean_ctor_set(v_reuseFailAlloc_331_, 2, v___x_326_);
v___x_328_ = v_reuseFailAlloc_331_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
lean_object* v___x_329_; 
v___x_329_ = lean_array_uset(v_x_305_, v___x_325_, v___x_328_);
v_x_305_ = v___x_329_;
v_x_306_ = v_tail_309_;
goto _start;
}
}
}
else
{
return v_x_305_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2___redArg(lean_object* v_i_333_, lean_object* v_source_334_, lean_object* v_target_335_){
_start:
{
lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_336_ = lean_array_get_size(v_source_334_);
v___x_337_ = lean_nat_dec_lt(v_i_333_, v___x_336_);
if (v___x_337_ == 0)
{
lean_dec_ref(v_source_334_);
lean_dec(v_i_333_);
return v_target_335_;
}
else
{
lean_object* v_xs_338_; lean_object* v_es_339_; lean_object* v___x_340_; lean_object* v_source_341_; lean_object* v_target_342_; lean_object* v___x_343_; lean_object* v___x_344_; 
v_xs_338_ = lean_ensure_exclusive_array(v_source_334_);
v_es_339_ = lean_array_fget_borrowed(v_xs_338_, v_i_333_);
v___x_340_ = lean_box(0);
v_source_341_ = lean_array_fset_exclusive_no_dec(v_xs_338_, v_i_333_, v___x_340_);
v_target_342_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2_spec__3___redArg(v_target_335_, v_es_339_);
v___x_343_ = lean_unsigned_to_nat(1u);
v___x_344_ = lean_nat_add(v_i_333_, v___x_343_);
lean_dec(v_i_333_);
v_i_333_ = v___x_344_;
v_source_334_ = v_source_341_;
v_target_335_ = v_target_342_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1___redArg(lean_object* v_data_346_){
_start:
{
lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v_nbuckets_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_347_ = lean_array_get_size(v_data_346_);
v___x_348_ = lean_unsigned_to_nat(2u);
v_nbuckets_349_ = lean_nat_mul(v___x_347_, v___x_348_);
v___x_350_ = lean_unsigned_to_nat(0u);
v___x_351_ = lean_box(0);
v___x_352_ = lean_mk_array(v_nbuckets_349_, v___x_351_);
v___x_353_ = lean_array_propagate_mark(v_data_346_, v___x_352_);
v___x_354_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2___redArg(v___x_350_, v_data_346_, v___x_353_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__2___redArg(lean_object* v_a_355_, lean_object* v_b_356_, lean_object* v_x_357_){
_start:
{
if (!lean_is_scalar(v_x_357_))
{
lean_object* v_key_358_; lean_object* v_value_359_; lean_object* v_tail_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_372_; 
v_key_358_ = lean_ctor_get(v_x_357_, 0);
v_value_359_ = lean_ctor_get(v_x_357_, 1);
v_tail_360_ = lean_ctor_get(v_x_357_, 2);
v_isSharedCheck_372_ = !lean_is_exclusive(v_x_357_);
if (v_isSharedCheck_372_ == 0)
{
v___x_362_ = v_x_357_;
v_isShared_363_ = v_isSharedCheck_372_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_tail_360_);
lean_inc(v_value_359_);
lean_inc(v_key_358_);
lean_dec(v_x_357_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_372_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
uint8_t v___x_364_; 
v___x_364_ = l_Lean_instBEqFVarId_beq(v_key_358_, v_a_355_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; lean_object* v___x_367_; 
v___x_365_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__2___redArg(v_a_355_, v_b_356_, v_tail_360_);
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 2, v___x_365_);
v___x_367_ = v___x_362_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v_key_358_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v_value_359_);
lean_ctor_set(v_reuseFailAlloc_368_, 2, v___x_365_);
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
lean_object* v___x_370_; 
lean_dec(v_value_359_);
lean_dec(v_key_358_);
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 1, v_b_356_);
lean_ctor_set(v___x_362_, 0, v_a_355_);
v___x_370_ = v___x_362_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_a_355_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v_b_356_);
lean_ctor_set(v_reuseFailAlloc_371_, 2, v_tail_360_);
v___x_370_ = v_reuseFailAlloc_371_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
return v___x_370_;
}
}
}
}
else
{
lean_dec(v_b_356_);
lean_dec(v_a_355_);
return v_x_357_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0___redArg(lean_object* v_a_373_, lean_object* v_x_374_){
_start:
{
if (!lean_is_scalar(v_x_374_))
{
lean_object* v_key_376_; lean_object* v_tail_377_; uint8_t v___x_378_; 
v_key_376_ = lean_ctor_get(v_x_374_, 0);
v_tail_377_ = lean_ctor_get(v_x_374_, 2);
v___x_378_ = l_Lean_instBEqFVarId_beq(v_key_376_, v_a_373_);
if (v___x_378_ == 0)
{
v_x_374_ = v_tail_377_;
goto _start;
}
else
{
return v___x_378_;
}
}
else
{
uint8_t v___x_375_; 
v___x_375_ = 0;
return v___x_375_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0___redArg___boxed(lean_object* v_a_380_, lean_object* v_x_381_){
_start:
{
uint8_t v_res_382_; lean_object* v_r_383_; 
v_res_382_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0___redArg(v_a_380_, v_x_381_);
lean_dec(v_x_381_);
lean_dec(v_a_380_);
v_r_383_ = lean_box(v_res_382_);
return v_r_383_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0___redArg(lean_object* v_m_384_, lean_object* v_a_385_, lean_object* v_b_386_){
_start:
{
lean_object* v_size_387_; lean_object* v_buckets_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_431_; 
v_size_387_ = lean_ctor_get(v_m_384_, 0);
v_buckets_388_ = lean_ctor_get(v_m_384_, 1);
v_isSharedCheck_431_ = !lean_is_exclusive(v_m_384_);
if (v_isSharedCheck_431_ == 0)
{
v___x_390_ = v_m_384_;
v_isShared_391_ = v_isSharedCheck_431_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_buckets_388_);
lean_inc(v_size_387_);
lean_dec(v_m_384_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_431_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_392_; uint64_t v___x_393_; uint64_t v___x_394_; uint64_t v___x_395_; uint64_t v_fold_396_; uint64_t v___x_397_; uint64_t v___x_398_; uint64_t v___x_399_; size_t v___x_400_; size_t v___x_401_; size_t v___x_402_; size_t v___x_403_; size_t v___x_404_; lean_object* v_bkt_405_; uint8_t v___x_406_; 
v___x_392_ = lean_array_get_size(v_buckets_388_);
v___x_393_ = l_Lean_instHashableFVarId_hash(v_a_385_);
v___x_394_ = 32ULL;
v___x_395_ = lean_uint64_shift_right(v___x_393_, v___x_394_);
v_fold_396_ = lean_uint64_xor(v___x_393_, v___x_395_);
v___x_397_ = 16ULL;
v___x_398_ = lean_uint64_shift_right(v_fold_396_, v___x_397_);
v___x_399_ = lean_uint64_xor(v_fold_396_, v___x_398_);
v___x_400_ = lean_uint64_to_usize(v___x_399_);
v___x_401_ = lean_usize_of_nat(v___x_392_);
v___x_402_ = ((size_t)1ULL);
v___x_403_ = lean_usize_sub(v___x_401_, v___x_402_);
v___x_404_ = lean_usize_land(v___x_400_, v___x_403_);
v_bkt_405_ = lean_array_uget_borrowed(v_buckets_388_, v___x_404_);
v___x_406_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0___redArg(v_a_385_, v_bkt_405_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v_size_x27_408_; lean_object* v___x_409_; lean_object* v_buckets_x27_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; uint8_t v___x_416_; 
v___x_407_ = lean_unsigned_to_nat(1u);
v_size_x27_408_ = lean_nat_add(v_size_387_, v___x_407_);
lean_dec(v_size_387_);
lean_inc(v_bkt_405_);
v___x_409_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_409_, 0, v_a_385_);
lean_ctor_set(v___x_409_, 1, v_b_386_);
lean_ctor_set(v___x_409_, 2, v_bkt_405_);
v_buckets_x27_410_ = lean_array_uset(v_buckets_388_, v___x_404_, v___x_409_);
v___x_411_ = lean_unsigned_to_nat(4u);
v___x_412_ = lean_nat_mul(v_size_x27_408_, v___x_411_);
v___x_413_ = lean_unsigned_to_nat(3u);
v___x_414_ = lean_nat_div(v___x_412_, v___x_413_);
lean_dec(v___x_412_);
v___x_415_ = lean_array_get_size(v_buckets_x27_410_);
v___x_416_ = lean_nat_dec_le(v___x_414_, v___x_415_);
lean_dec(v___x_414_);
if (v___x_416_ == 0)
{
lean_object* v_val_417_; lean_object* v___x_419_; 
v_val_417_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1___redArg(v_buckets_x27_410_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 1, v_val_417_);
lean_ctor_set(v___x_390_, 0, v_size_x27_408_);
v___x_419_ = v___x_390_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_size_x27_408_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_val_417_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
return v___x_419_;
}
}
else
{
lean_object* v___x_422_; 
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 1, v_buckets_x27_410_);
lean_ctor_set(v___x_390_, 0, v_size_x27_408_);
v___x_422_ = v___x_390_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v_size_x27_408_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_buckets_x27_410_);
v___x_422_ = v_reuseFailAlloc_423_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
return v___x_422_;
}
}
}
else
{
lean_object* v___x_424_; lean_object* v_buckets_x27_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_429_; 
lean_inc(v_bkt_405_);
v___x_424_ = lean_box(0);
v_buckets_x27_425_ = lean_array_uset(v_buckets_388_, v___x_404_, v___x_424_);
v___x_426_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__2___redArg(v_a_385_, v_b_386_, v_bkt_405_);
v___x_427_ = lean_array_uset(v_buckets_x27_425_, v___x_404_, v___x_426_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 1, v___x_427_);
v___x_429_ = v___x_390_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_size_387_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v___x_427_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_replaceLet___redArg(lean_object* v_decl_432_, lean_object* v_fvarId_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
uint8_t v___x_437_; lean_object* v___y_438_; uint8_t v___y_439_; 
v___x_437_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v___x_437_, v_decl_432_, v_a_435_);
v___y_438_ = _res.v0;
v___y_439_ = _res.v1;
}
if (v___y_439_ == 0)
{
lean_object* v_fvarId_440_; lean_object* v___x_441_; lean_object* v_map_442_; lean_object* v_subst_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_455_; 
lean_dec(v___y_438_);
v_fvarId_440_ = lean_ctor_get(v_decl_432_, 0);
lean_inc(v_fvarId_440_);
lean_dec_ref(v_decl_432_);
v___x_441_ = lean_st_ref_take(v_a_434_);
v_map_442_ = lean_ctor_get(v___x_441_, 0);
v_subst_443_ = lean_ctor_get(v___x_441_, 1);
v_isSharedCheck_455_ = !lean_is_exclusive(v___x_441_);
if (v_isSharedCheck_455_ == 0)
{
v___x_445_ = v___x_441_;
v_isShared_446_ = v_isSharedCheck_455_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_subst_443_);
lean_inc(v_map_442_);
lean_dec(v___x_441_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_455_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_451_; 
v___x_447_ = lean_box(0);
v___x_448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_448_, 0, v_fvarId_433_);
v___x_449_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0___redArg(v_subst_443_, v_fvarId_440_, v___x_448_);
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 1, v___x_449_);
v___x_451_ = v___x_445_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_map_442_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v___x_449_);
v___x_451_ = v_reuseFailAlloc_454_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
lean_object* v___x_452_; uint8_t v_tag_453_; 
v___x_452_ = lean_st_ref_put(v_a_434_, v___x_451_);
v_tag_453_ = 0;
struct lean_results_1 _res = {v___x_447_, v_tag_453_};
return _res;
}
}
}
else
{
lean_dec(v_fvarId_433_);
lean_dec_ref(v_decl_432_);
struct lean_results_1 _res = {v___y_438_, v___y_439_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_replaceLet___redArg___boxed(lean_object* v_decl_456_, lean_object* v_fvarId_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_replaceLet___redArg(v_decl_456_, v_fvarId_457_, v_a_458_, v_a_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v_a_459_);
lean_dec(v_a_458_);
return v_res_461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_replaceLet(lean_object* v_decl_462_, lean_object* v_fvarId_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
return l_Lean_Compiler_LCNF_CSE_replaceLet___redArg(v_decl_462_, v_fvarId_463_, v_a_464_, v_a_466_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_replaceLet___boxed(lean_object* v_decl_472_, lean_object* v_fvarId_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_replaceLet(v_decl_472_, v_fvarId_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
lean_dec(v_a_476_);
lean_dec_ref(v_a_475_);
lean_dec(v_a_474_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0(lean_object* v_00_u03b2_481_, lean_object* v_m_482_, lean_object* v_a_483_, lean_object* v_b_484_){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0___redArg(v_m_482_, v_a_483_, v_b_484_);
return v___x_485_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0(lean_object* v_00_u03b2_486_, lean_object* v_a_487_, lean_object* v_x_488_){
_start:
{
uint8_t v___x_489_; 
v___x_489_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0___redArg(v_a_487_, v_x_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0___boxed(lean_object* v_00_u03b2_490_, lean_object* v_a_491_, lean_object* v_x_492_){
_start:
{
uint8_t v_res_493_; lean_object* v_r_494_; 
v_res_493_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__0(v_00_u03b2_490_, v_a_491_, v_x_492_);
lean_dec(v_x_492_);
lean_dec(v_a_491_);
v_r_494_ = lean_box(v_res_493_);
return v_r_494_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1(lean_object* v_00_u03b2_495_, lean_object* v_data_496_){
_start:
{
lean_object* v___x_497_; 
v___x_497_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1___redArg(v_data_496_);
return v___x_497_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__2(lean_object* v_00_u03b2_498_, lean_object* v_a_499_, lean_object* v_b_500_, lean_object* v_x_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__2___redArg(v_a_499_, v_b_500_, v_x_501_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_503_, lean_object* v_i_504_, lean_object* v_source_505_, lean_object* v_target_506_){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2___redArg(v_i_504_, v_source_505_, v_target_506_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_508_, lean_object* v_x_509_, lean_object* v_x_510_){
_start:
{
lean_object* v___x_511_; 
v___x_511_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0_spec__1_spec__2_spec__3___redArg(v_x_509_, v_x_510_);
return v___x_511_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_replaceFun___redArg(lean_object* v_decl_512_, lean_object* v_fvarId_513_, lean_object* v_a_514_, lean_object* v_a_515_){
_start:
{
uint8_t v___x_517_; uint8_t v___x_518_; lean_object* v___y_519_; uint8_t v___y_520_; 
v___x_517_ = 0;
v___x_518_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v___x_517_, v_decl_512_, v___x_518_, v_a_515_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
lean_object* v_fvarId_521_; lean_object* v___x_522_; lean_object* v_map_523_; lean_object* v_subst_524_; lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_536_; 
lean_dec(v___y_519_);
v_fvarId_521_ = lean_ctor_get(v_decl_512_, 0);
lean_inc(v_fvarId_521_);
lean_dec_ref(v_decl_512_);
v___x_522_ = lean_st_ref_take(v_a_514_);
v_map_523_ = lean_ctor_get(v___x_522_, 0);
v_subst_524_ = lean_ctor_get(v___x_522_, 1);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_522_);
if (v_isSharedCheck_536_ == 0)
{
v___x_526_ = v___x_522_;
v_isShared_527_ = v_isSharedCheck_536_;
goto v_resetjp_525_;
}
else
{
lean_inc(v_subst_524_);
lean_inc(v_map_523_);
lean_dec(v___x_522_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_536_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_532_; 
v___x_528_ = lean_box(0);
v___x_529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_529_, 0, v_fvarId_513_);
v___x_530_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_CSE_replaceLet_spec__0___redArg(v_subst_524_, v_fvarId_521_, v___x_529_);
if (v_isShared_527_ == 0)
{
lean_ctor_set(v___x_526_, 1, v___x_530_);
v___x_532_ = v___x_526_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_map_523_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v___x_530_);
v___x_532_ = v_reuseFailAlloc_535_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
lean_object* v___x_533_; uint8_t v_tag_534_; 
v___x_533_ = lean_st_ref_put(v_a_514_, v___x_532_);
v_tag_534_ = 0;
struct lean_results_1 _res = {v___x_528_, v_tag_534_};
return _res;
}
}
}
else
{
lean_dec(v_fvarId_513_);
lean_dec_ref(v_decl_512_);
struct lean_results_1 _res = {v___y_519_, v___y_520_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_replaceFun___redArg___boxed(lean_object* v_decl_537_, lean_object* v_fvarId_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_){
_start:
{
lean_object* v_res_542_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_replaceFun___redArg(v_decl_537_, v_fvarId_538_, v_a_539_, v_a_540_);
v_res_542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_542_, 0, _res.v0);
}
lean_dec(v_a_540_);
lean_dec(v_a_539_);
return v_res_542_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_replaceFun(lean_object* v_decl_543_, lean_object* v_fvarId_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_){
_start:
{
return l_Lean_Compiler_LCNF_CSE_replaceFun___redArg(v_decl_543_, v_fvarId_544_, v_a_545_, v_a_547_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_replaceFun___boxed(lean_object* v_decl_553_, lean_object* v_fvarId_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_replaceFun(v_decl_553_, v_fvarId_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
lean_dec(v_a_555_);
return v_res_561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_hasNeverExtract___redArg(lean_object* v_v_562_, lean_object* v_a_563_){
_start:
{
if (lean_obj_tag(v_v_562_) == 3)
{
lean_object* v_declName_565_; lean_object* v___x_566_; lean_object* v_env_567_; uint8_t v___x_568_; uint8_t v_tag_569_; lean_object* v___x_570_; 
v_declName_565_ = lean_ctor_get(v_v_562_, 0);
lean_inc(v_declName_565_);
lean_dec_ref_known(v_v_562_, 3);
v___x_566_ = lean_st_ref_get(v_a_563_);
v_env_567_ = lean_ctor_get(v___x_566_, 0);
lean_inc_ref(v_env_567_);
lean_dec(v___x_566_);
v___x_568_ = l_Lean_hasNeverExtractAttribute(v_env_567_, v_declName_565_);
lean_dec_ref(v_env_567_);
v_tag_569_ = 0;
v___x_570_ = lean_box(v___x_568_);
struct lean_results_1 _res = {v___x_570_, v_tag_569_};
return _res;
}
else
{
uint8_t v___x_571_; uint8_t v_tag_572_; lean_object* v___x_573_; 
lean_dec(v_v_562_);
v___x_571_ = 0;
v_tag_572_ = 0;
v___x_573_ = lean_box(v___x_571_);
struct lean_results_1 _res = {v___x_573_, v_tag_572_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_hasNeverExtract___redArg___boxed(lean_object* v_v_574_, lean_object* v_a_575_, lean_object* v_a_576_){
_start:
{
lean_object* v_res_577_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_hasNeverExtract___redArg(v_v_574_, v_a_575_);
v_res_577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_577_, 0, _res.v0);
}
lean_dec(v_a_575_);
return v_res_577_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CSE_hasNeverExtract(lean_object* v_v_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_){
_start:
{
return l_Lean_Compiler_LCNF_CSE_hasNeverExtract___redArg(v_v_578_, v_a_582_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CSE_hasNeverExtract___boxed(lean_object* v_v_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_){
_start:
{
lean_object* v_res_592_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_hasNeverExtract(v_v_586_, v_a_587_, v_a_588_, v_a_589_, v_a_590_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
lean_dec(v_a_590_);
lean_dec_ref(v_a_589_);
lean_dec(v_a_588_);
lean_dec_ref(v_a_587_);
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl___lam__0(lean_object* v_a_593_, lean_object* v_map_594_, lean_object* v_a_x3f_595_){
_start:
{
lean_object* v___x_597_; lean_object* v_subst_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_608_; 
v___x_597_ = lean_st_ref_take(v_a_593_);
v_subst_598_ = lean_ctor_get(v___x_597_, 1);
v_isSharedCheck_608_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_608_ == 0)
{
lean_object* v_unused_609_; 
v_unused_609_ = lean_ctor_get(v___x_597_, 0);
lean_dec(v_unused_609_);
v___x_600_ = v___x_597_;
v_isShared_601_ = v_isSharedCheck_608_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_subst_598_);
lean_dec(v___x_597_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_608_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___x_602_; lean_object* v___x_604_; 
v___x_602_ = lean_box(0);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 0, v_map_594_);
v___x_604_ = v___x_600_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_map_594_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_subst_598_);
v___x_604_ = v_reuseFailAlloc_607_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
lean_object* v___x_605_; uint8_t v_tag_606_; 
v___x_605_ = lean_st_ref_put(v_a_593_, v___x_604_);
v_tag_606_ = 0;
struct lean_results_1 _res = {v___x_602_, v_tag_606_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl___lam__0___boxed(lean_object* v_a_610_, lean_object* v_map_611_, lean_object* v_a_x3f_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_res_614_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl___lam__0(v_a_610_, v_map_611_, v_a_x3f_612_);
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
lean_dec(v_a_x3f_612_);
lean_dec(v_a_610_);
return v_res_614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5___redArg(uint8_t v_pu_615_, uint8_t v_t_616_, lean_object* v_args_617_, lean_object* v___y_618_){
_start:
{
lean_object* v___x_620_; lean_object* v_subst_621_; lean_object* v___x_622_; uint8_t v_tag_623_; 
v___x_620_ = lean_st_ref_get(v___y_618_);
v_subst_621_ = lean_ctor_get(v___x_620_, 1);
lean_inc_ref(v_subst_621_);
lean_dec(v___x_620_);
v___x_622_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_615_, v_subst_621_, v_args_617_, v_t_616_);
lean_dec_ref(v_subst_621_);
v_tag_623_ = 0;
struct lean_results_1 _res = {v___x_622_, v_tag_623_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5___redArg___boxed(lean_object* v_pu_624_, lean_object* v_t_625_, lean_object* v_args_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
uint8_t v_pu_boxed_629_; uint8_t v_t_boxed_630_; lean_object* v_res_631_; 
v_pu_boxed_629_ = lean_unbox(v_pu_624_);
v_t_boxed_630_ = lean_unbox(v_t_625_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5___redArg(v_pu_boxed_629_, v_t_boxed_630_, v_args_626_, v___y_627_);
v_res_631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_631_, 0, _res.v0);
}
lean_dec(v___y_627_);
return v_res_631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2___redArg(uint8_t v_pu_632_, uint8_t v_t_633_, lean_object* v_decl_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
lean_object* v_type_638_; lean_object* v_value_639_; lean_object* v___x_640_; lean_object* v_subst_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v_subst_644_; lean_object* v___x_645_; 
v_type_638_ = lean_ctor_get(v_decl_634_, 2);
v_value_639_ = lean_ctor_get(v_decl_634_, 3);
v___x_640_ = lean_st_ref_get(v___y_635_);
v_subst_641_ = lean_ctor_get(v___x_640_, 1);
lean_inc_ref(v_subst_641_);
lean_dec(v___x_640_);
lean_inc_ref(v_type_638_);
v___x_642_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_632_, v_subst_641_, v_t_633_, v_type_638_);
lean_dec_ref(v_subst_641_);
v___x_643_ = lean_st_ref_get(v___y_635_);
v_subst_644_ = lean_ctor_get(v___x_643_, 1);
lean_inc_ref(v_subst_644_);
lean_dec(v___x_643_);
lean_inc(v_value_639_);
v___x_645_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_632_, v_subst_644_, v_value_639_, v_t_633_);
lean_dec_ref(v_subst_644_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_632_, v_decl_634_, v___x_642_, v___x_645_, v___y_636_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2___redArg___boxed(lean_object* v_pu_648_, lean_object* v_t_649_, lean_object* v_decl_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
uint8_t v_pu_boxed_654_; uint8_t v_t_boxed_655_; lean_object* v_res_656_; 
v_pu_boxed_654_ = lean_unbox(v_pu_648_);
v_t_boxed_655_ = lean_unbox(v_t_649_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2___redArg(v_pu_boxed_654_, v_t_boxed_655_, v_decl_650_, v___y_651_, v___y_652_);
v_res_656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_656_, 0, _res.v0);
}
lean_dec(v___y_652_);
lean_dec(v___y_651_);
return v_res_656_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___lam__0(lean_object* v___y_657_, lean_object* v_map_658_, lean_object* v_a_x3f_659_){
_start:
{
lean_object* v___x_661_; lean_object* v_subst_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_672_; 
v___x_661_ = lean_st_ref_take(v___y_657_);
v_subst_662_ = lean_ctor_get(v___x_661_, 1);
v_isSharedCheck_672_ = !lean_is_exclusive(v___x_661_);
if (v_isSharedCheck_672_ == 0)
{
lean_object* v_unused_673_; 
v_unused_673_ = lean_ctor_get(v___x_661_, 0);
lean_dec(v_unused_673_);
v___x_664_ = v___x_661_;
v_isShared_665_ = v_isSharedCheck_672_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_subst_662_);
lean_dec(v___x_661_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_672_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = lean_box(0);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 0, v_map_658_);
v___x_668_ = v___x_664_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v_map_658_);
lean_ctor_set(v_reuseFailAlloc_671_, 1, v_subst_662_);
v___x_668_ = v_reuseFailAlloc_671_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_669_; uint8_t v_tag_670_; 
v___x_669_ = lean_st_ref_put(v___y_657_, v___x_668_);
v_tag_670_ = 0;
struct lean_results_1 _res = {v___x_666_, v_tag_670_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___lam__0___boxed(lean_object* v___y_674_, lean_object* v_map_675_, lean_object* v_a_x3f_676_, lean_object* v___y_677_){
_start:
{
lean_object* v_res_678_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___lam__0(v___y_674_, v_map_675_, v_a_x3f_676_);
v_res_678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_678_, 0, _res.v0);
}
lean_dec(v_a_x3f_676_);
lean_dec(v___y_674_);
return v_res_678_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0___redArg(uint8_t v_pu_679_, uint8_t v_t_680_, lean_object* v_i_681_, lean_object* v_as_682_, lean_object* v___y_683_, lean_object* v___y_684_){
_start:
{
lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_686_ = lean_array_get_size(v_as_682_);
v___x_687_ = lean_nat_dec_lt(v_i_681_, v___x_686_);
if (v___x_687_ == 0)
{
uint8_t v_tag_688_; 
lean_dec(v_i_681_);
v_tag_688_ = 0;
struct lean_results_1 _res = {v_as_682_, v_tag_688_};
return _res;
}
else
{
lean_object* v_a_689_; lean_object* v_type_690_; lean_object* v___x_691_; lean_object* v_subst_692_; lean_object* v___x_693_; lean_object* v___y_694_; uint8_t v___y_695_; 
v_a_689_ = lean_array_fget_borrowed(v_as_682_, v_i_681_);
v_type_690_ = lean_ctor_get(v_a_689_, 2);
v___x_691_ = lean_st_ref_get(v___y_683_);
v_subst_692_ = lean_ctor_get(v___x_691_, 1);
lean_inc_ref(v_subst_692_);
lean_dec(v___x_691_);
lean_inc_ref(v_type_690_);
v___x_693_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_679_, v_subst_692_, v_t_680_, v_type_690_);
lean_dec_ref(v_subst_692_);
lean_inc(v_a_689_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_679_, v_a_689_, v___x_693_, v___y_684_);
v___y_694_ = _res.v0;
v___y_695_ = _res.v1;
}
if (v___y_695_ == 0)
{
size_t v___x_696_; size_t v___x_697_; uint8_t v___x_698_; 
v___x_696_ = lean_ptr_addr(v_a_689_);
v___x_697_ = lean_ptr_addr(v___y_694_);
v___x_698_ = lean_usize_dec_eq(v___x_696_, v___x_697_);
if (v___x_698_ == 0)
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_699_ = lean_unsigned_to_nat(1u);
v___x_700_ = lean_nat_add(v_i_681_, v___x_699_);
v___x_701_ = lean_array_fset(v_as_682_, v_i_681_, v___y_694_);
lean_dec(v_i_681_);
v_i_681_ = v___x_700_;
v_as_682_ = v___x_701_;
goto _start;
}
else
{
lean_object* v___x_704_; lean_object* v___x_705_; 
lean_dec(v___y_694_);
v___x_704_ = lean_unsigned_to_nat(1u);
v___x_705_ = lean_nat_add(v_i_681_, v___x_704_);
lean_dec(v_i_681_);
v_i_681_ = v___x_705_;
goto _start;
}
}
else
{
uint8_t v_tag_708_; 
lean_dec_ref(v_as_682_);
lean_dec(v_i_681_);
v_tag_708_ = 1;
struct lean_results_1 _res = {v___y_694_, v_tag_708_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0___redArg___boxed(lean_object* v_pu_709_, lean_object* v_t_710_, lean_object* v_i_711_, lean_object* v_as_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
uint8_t v_pu_boxed_716_; uint8_t v_t_boxed_717_; lean_object* v_res_718_; 
v_pu_boxed_716_ = lean_unbox(v_pu_709_);
v_t_boxed_717_ = lean_unbox(v_t_710_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0___redArg(v_pu_boxed_716_, v_t_boxed_717_, v_i_711_, v_as_712_, v___y_713_, v___y_714_);
v_res_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_718_, 0, _res.v0);
}
lean_dec(v___y_714_);
lean_dec(v___y_713_);
return v_res_718_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0(uint8_t v_pu_719_, uint8_t v_t_720_, lean_object* v_ps_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
lean_object* v___x_728_; 
v___x_728_ = lean_unsigned_to_nat(0u);
return l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0___redArg(v_pu_719_, v_t_720_, v___x_728_, v_ps_721_, v___y_722_, v___y_724_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0___boxed(lean_object* v_pu_731_, lean_object* v_t_732_, lean_object* v_ps_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
uint8_t v_pu_boxed_740_; uint8_t v_t_boxed_741_; lean_object* v_res_742_; 
v_pu_boxed_740_ = lean_unbox(v_pu_731_);
v_t_boxed_741_ = lean_unbox(v_t_732_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0(v_pu_boxed_740_, v_t_boxed_741_, v_ps_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
v_res_742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_742_, 0, _res.v0);
}
lean_dec(v___y_738_);
lean_dec_ref(v___y_737_);
lean_dec(v___y_736_);
lean_dec_ref(v___y_735_);
lean_dec(v___y_734_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6___redArg(lean_object* v_keys_743_, lean_object* v_vals_744_, lean_object* v_k_745_, lean_object* v_miss_746_, size_t v_i_747_){
_start:
{
size_t v___x_748_; uint8_t v___x_749_; 
v___x_748_ = lean_array_size(v_keys_743_);
v___x_749_ = lean_usize_dec_lt(v_i_747_, v___x_748_);
if (v___x_749_ == 0)
{
lean_inc(v_miss_746_);
return v_miss_746_;
}
else
{
lean_object* v_key_750_; uint8_t v___x_751_; 
v_key_750_ = lean_array_uget_borrowed(v_keys_743_, v_i_747_);
v___x_751_ = lean_expr_eqv(v_k_745_, v_key_750_);
if (v___x_751_ == 0)
{
size_t v___x_752_; size_t v___x_753_; 
v___x_752_ = ((size_t)1ULL);
v___x_753_ = lean_usize_add(v_i_747_, v___x_752_);
v_i_747_ = v___x_753_;
goto _start;
}
else
{
lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_755_ = lean_array_uget_borrowed(v_vals_744_, v_i_747_);
lean_inc(v___x_755_);
v___x_756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
return v___x_756_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6___redArg___boxed(lean_object* v_keys_757_, lean_object* v_vals_758_, lean_object* v_k_759_, lean_object* v_miss_760_, lean_object* v_i_761_){
_start:
{
size_t v_i_boxed_762_; lean_object* v_res_763_; 
v_i_boxed_762_ = lean_unbox_usize(v_i_761_);
lean_dec(v_i_761_);
v_res_763_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6___redArg(v_keys_757_, v_vals_758_, v_k_759_, v_miss_760_, v_i_boxed_762_);
lean_dec(v_miss_760_);
lean_dec_ref(v_k_759_);
lean_dec_ref(v_vals_758_);
lean_dec_ref(v_keys_757_);
return v_res_763_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4___redArg(lean_object* v_x_764_, size_t v_x_765_, lean_object* v_x_766_){
_start:
{
if (lean_ptr_tag(v_x_764_) == 0)
{
lean_object* v_es_767_; lean_object* v___x_768_; size_t v___x_769_; size_t v___x_770_; lean_object* v_j_771_; lean_object* v___x_772_; 
v_es_767_ = lean_ctor_get(v_x_764_, 0);
v___x_768_ = lean_box(2);
v___x_769_ = ((size_t)31ULL);
v___x_770_ = lean_usize_land(v_x_765_, v___x_769_);
v_j_771_ = lean_usize_to_nat(v___x_770_);
v___x_772_ = lean_array_get_borrowed(v___x_768_, v_es_767_, v_j_771_);
lean_dec(v_j_771_);
switch(lean_obj_tag(v___x_772_))
{
case 0:
{
lean_object* v_key_773_; lean_object* v_val_774_; uint8_t v___x_775_; 
v_key_773_ = lean_ctor_get(v___x_772_, 0);
v_val_774_ = lean_ctor_get(v___x_772_, 1);
v___x_775_ = lean_expr_eqv(v_x_766_, v_key_773_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; 
v___x_776_ = lean_box(0);
return v___x_776_;
}
else
{
lean_object* v___x_777_; 
lean_inc(v_val_774_);
v___x_777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_777_, 0, v_val_774_);
return v___x_777_;
}
}
case 1:
{
lean_object* v_node_778_; size_t v___x_779_; size_t v___x_780_; 
v_node_778_ = lean_ctor_get(v___x_772_, 0);
v___x_779_ = ((size_t)5ULL);
v___x_780_ = lean_usize_shift_right(v_x_765_, v___x_779_);
v_x_764_ = v_node_778_;
v_x_765_ = v___x_780_;
goto _start;
}
case 2:
{
lean_object* v___x_782_; 
v___x_782_ = lean_box(0);
return v___x_782_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_783_; lean_object* v_vs_784_; lean_object* v___x_785_; size_t v_i_786_; lean_object* v___x_787_; 
v_ks_783_ = lean_ctor_get(v_x_764_, 0);
v_vs_784_ = lean_ctor_get(v_x_764_, 1);
v___x_785_ = lean_box(0);
v_i_786_ = ((size_t)0ULL);
v___x_787_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6___redArg(v_ks_783_, v_vs_784_, v_x_766_, v___x_785_, v_i_786_);
return v___x_787_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4___redArg___boxed(lean_object* v_x_788_, lean_object* v_x_789_, lean_object* v_x_790_){
_start:
{
size_t v_x_13392__boxed_791_; lean_object* v_res_792_; 
v_x_13392__boxed_791_ = lean_unbox_usize(v_x_789_);
lean_dec(v_x_789_);
v_res_792_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4___redArg(v_x_788_, v_x_13392__boxed_791_, v_x_790_);
lean_dec_ref(v_x_790_);
lean_dec_ref(v_x_788_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___redArg(lean_object* v_x_793_, lean_object* v_x_794_){
_start:
{
uint64_t v___x_795_; size_t v___x_796_; lean_object* v___x_797_; 
v___x_795_ = l_Lean_Expr_hash(v_x_794_);
v___x_796_ = lean_uint64_to_usize(v___x_795_);
v___x_797_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4___redArg(v_x_793_, v___x_796_, v_x_794_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___redArg___boxed(lean_object* v_x_798_, lean_object* v_x_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___redArg(v_x_798_, v_x_799_);
lean_dec_ref(v_x_799_);
lean_dec_ref(v_x_798_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9_spec__11___redArg(lean_object* v_x_801_, lean_object* v_x_802_, lean_object* v_x_803_, lean_object* v_x_804_){
_start:
{
lean_object* v_ks_805_; lean_object* v_vs_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_830_; 
v_ks_805_ = lean_ctor_get(v_x_801_, 0);
v_vs_806_ = lean_ctor_get(v_x_801_, 1);
v_isSharedCheck_830_ = !lean_is_exclusive(v_x_801_);
if (v_isSharedCheck_830_ == 0)
{
v___x_808_ = v_x_801_;
v_isShared_809_ = v_isSharedCheck_830_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_vs_806_);
lean_inc(v_ks_805_);
lean_dec(v_x_801_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_830_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v___x_810_; uint8_t v___x_811_; 
v___x_810_ = lean_array_get_size(v_ks_805_);
v___x_811_ = lean_nat_dec_lt(v_x_802_, v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_815_; 
lean_dec(v_x_802_);
v___x_812_ = lean_array_push(v_ks_805_, v_x_803_);
v___x_813_ = lean_array_push(v_vs_806_, v_x_804_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 1, v___x_813_);
lean_ctor_set(v___x_808_, 0, v___x_812_);
v___x_815_ = v___x_808_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v___x_812_);
lean_ctor_set(v_reuseFailAlloc_816_, 1, v___x_813_);
v___x_815_ = v_reuseFailAlloc_816_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
return v___x_815_;
}
}
else
{
lean_object* v_k_x27_817_; uint8_t v___x_818_; 
v_k_x27_817_ = lean_array_fget_borrowed(v_ks_805_, v_x_802_);
v___x_818_ = lean_expr_eqv(v_x_803_, v_k_x27_817_);
if (v___x_818_ == 0)
{
lean_object* v___x_820_; 
if (v_isShared_809_ == 0)
{
v___x_820_ = v___x_808_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v_ks_805_);
lean_ctor_set(v_reuseFailAlloc_824_, 1, v_vs_806_);
v___x_820_ = v_reuseFailAlloc_824_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_821_ = lean_unsigned_to_nat(1u);
v___x_822_ = lean_nat_add(v_x_802_, v___x_821_);
lean_dec(v_x_802_);
v_x_801_ = v___x_820_;
v_x_802_ = v___x_822_;
goto _start;
}
}
else
{
lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_828_; 
v___x_825_ = lean_array_fset(v_ks_805_, v_x_802_, v_x_803_);
v___x_826_ = lean_array_fset(v_vs_806_, v_x_802_, v_x_804_);
lean_dec(v_x_802_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 1, v___x_826_);
lean_ctor_set(v___x_808_, 0, v___x_825_);
v___x_828_ = v___x_808_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_825_);
lean_ctor_set(v_reuseFailAlloc_829_, 1, v___x_826_);
v___x_828_ = v_reuseFailAlloc_829_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
return v___x_828_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9___redArg(lean_object* v_n_831_, lean_object* v_k_832_, lean_object* v_v_833_){
_start:
{
lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_834_ = lean_unsigned_to_nat(0u);
v___x_835_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9_spec__11___redArg(v_n_831_, v___x_834_, v_k_832_, v_v_833_);
return v___x_835_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_836_; 
v___x_836_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg(lean_object* v_x_837_, size_t v_x_838_, size_t v_x_839_, lean_object* v_x_840_, lean_object* v_x_841_){
_start:
{
if (lean_ptr_tag(v_x_837_) == 0)
{
lean_object* v_es_842_; size_t v___x_843_; size_t v___x_844_; lean_object* v_j_845_; lean_object* v___x_846_; uint8_t v___x_847_; 
v_es_842_ = lean_ctor_get(v_x_837_, 0);
v___x_843_ = ((size_t)31ULL);
v___x_844_ = lean_usize_land(v_x_838_, v___x_843_);
v_j_845_ = lean_usize_to_nat(v___x_844_);
v___x_846_ = lean_array_get_size(v_es_842_);
v___x_847_ = lean_nat_dec_lt(v_j_845_, v___x_846_);
if (v___x_847_ == 0)
{
lean_dec(v_j_845_);
lean_dec(v_x_841_);
lean_dec_ref(v_x_840_);
return v_x_837_;
}
else
{
lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_887_; 
lean_inc_ref(v_es_842_);
v_isSharedCheck_887_ = !lean_is_exclusive(v_x_837_);
if (v_isSharedCheck_887_ == 0)
{
lean_object* v_unused_888_; 
v_unused_888_ = lean_ctor_get(v_x_837_, 0);
lean_dec(v_unused_888_);
v___x_849_ = v_x_837_;
v_isShared_850_ = v_isSharedCheck_887_;
goto v_resetjp_848_;
}
else
{
lean_dec(v_x_837_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_887_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v_xs_851_; lean_object* v_v_852_; lean_object* v___x_853_; lean_object* v_xs_x27_854_; lean_object* v___y_856_; 
v_xs_851_ = lean_ensure_exclusive_array(v_es_842_);
v_v_852_ = lean_array_fget_borrowed(v_xs_851_, v_j_845_);
v___x_853_ = lean_box(0);
v_xs_x27_854_ = lean_array_fset_exclusive_no_dec(v_xs_851_, v_j_845_, v___x_853_);
switch(lean_obj_tag(v_v_852_))
{
case 0:
{
lean_object* v_key_861_; lean_object* v_val_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_872_; 
v_key_861_ = lean_ctor_get(v_v_852_, 0);
v_val_862_ = lean_ctor_get(v_v_852_, 1);
v_isSharedCheck_872_ = !lean_is_exclusive(v_v_852_);
if (v_isSharedCheck_872_ == 0)
{
v___x_864_ = v_v_852_;
v_isShared_865_ = v_isSharedCheck_872_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_val_862_);
lean_inc(v_key_861_);
lean_dec(v_v_852_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_872_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
uint8_t v___x_866_; 
v___x_866_ = lean_expr_eqv(v_x_840_, v_key_861_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; lean_object* v___x_868_; 
lean_del_object(v___x_864_);
v___x_867_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_861_, v_val_862_, v_x_840_, v_x_841_);
v___x_868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_868_, 0, v___x_867_);
v___y_856_ = v___x_868_;
goto v___jp_855_;
}
else
{
lean_object* v___x_870_; 
lean_dec(v_val_862_);
lean_dec(v_key_861_);
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 1, v_x_841_);
lean_ctor_set(v___x_864_, 0, v_x_840_);
v___x_870_ = v___x_864_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v_x_840_);
lean_ctor_set(v_reuseFailAlloc_871_, 1, v_x_841_);
v___x_870_ = v_reuseFailAlloc_871_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
v___y_856_ = v___x_870_;
goto v___jp_855_;
}
}
}
}
case 1:
{
lean_object* v_node_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_885_; 
v_node_873_ = lean_ctor_get(v_v_852_, 0);
v_isSharedCheck_885_ = !lean_is_exclusive(v_v_852_);
if (v_isSharedCheck_885_ == 0)
{
v___x_875_ = v_v_852_;
v_isShared_876_ = v_isSharedCheck_885_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_node_873_);
lean_dec(v_v_852_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_885_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
size_t v___x_877_; size_t v___x_878_; size_t v___x_879_; size_t v___x_880_; lean_object* v___x_881_; lean_object* v___x_883_; 
v___x_877_ = ((size_t)5ULL);
v___x_878_ = lean_usize_shift_right(v_x_838_, v___x_877_);
v___x_879_ = ((size_t)1ULL);
v___x_880_ = lean_usize_add(v_x_839_, v___x_879_);
v___x_881_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg(v_node_873_, v___x_878_, v___x_880_, v_x_840_, v_x_841_);
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 0, v___x_881_);
v___x_883_ = v___x_875_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v___x_881_);
v___x_883_ = v_reuseFailAlloc_884_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
v___y_856_ = v___x_883_;
goto v___jp_855_;
}
}
}
case 2:
{
lean_object* v___x_886_; 
v___x_886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_886_, 0, v_x_840_);
lean_ctor_set(v___x_886_, 1, v_x_841_);
v___y_856_ = v___x_886_;
goto v___jp_855_;
}
default: LEAN_UNREACHABLE();
}
v___jp_855_:
{
lean_object* v___x_857_; lean_object* v___x_859_; 
v___x_857_ = lean_array_fset(v_xs_x27_854_, v_j_845_, v___y_856_);
lean_dec(v_j_845_);
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 0, v___x_857_);
v___x_859_ = v___x_849_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v___x_857_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
}
}
}
else
{
lean_object* v_ks_889_; lean_object* v_vs_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_908_; 
v_ks_889_ = lean_ctor_get(v_x_837_, 0);
v_vs_890_ = lean_ctor_get(v_x_837_, 1);
v_isSharedCheck_908_ = !lean_is_exclusive(v_x_837_);
if (v_isSharedCheck_908_ == 0)
{
v___x_892_ = v_x_837_;
v_isShared_893_ = v_isSharedCheck_908_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_vs_890_);
lean_inc(v_ks_889_);
lean_dec(v_x_837_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_908_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v___x_895_; 
if (v_isShared_893_ == 0)
{
v___x_895_ = v___x_892_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v_ks_889_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v_vs_890_);
v___x_895_ = v_reuseFailAlloc_907_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
lean_object* v_newNode_896_; size_t v___x_897_; uint8_t v___x_898_; 
v_newNode_896_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9___redArg(v___x_895_, v_x_840_, v_x_841_);
v___x_897_ = ((size_t)7ULL);
v___x_898_ = lean_usize_dec_le(v___x_897_, v_x_839_);
if (v___x_898_ == 0)
{
lean_object* v___x_899_; lean_object* v___x_900_; uint8_t v___x_901_; 
v___x_899_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_896_);
v___x_900_ = lean_unsigned_to_nat(4u);
v___x_901_ = lean_nat_dec_lt(v___x_899_, v___x_900_);
lean_dec(v___x_899_);
if (v___x_901_ == 0)
{
lean_object* v_ks_902_; lean_object* v_vs_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; 
v_ks_902_ = lean_ctor_get(v_newNode_896_, 0);
lean_inc_ref(v_ks_902_);
v_vs_903_ = lean_ctor_get(v_newNode_896_, 1);
lean_inc_ref(v_vs_903_);
lean_dec_ref(v_newNode_896_);
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg___closed__0);
v___x_906_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10___redArg(v_x_839_, v_ks_902_, v_vs_903_, v___x_904_, v___x_905_);
lean_dec_ref(v_vs_903_);
lean_dec_ref(v_ks_902_);
return v___x_906_;
}
else
{
return v_newNode_896_;
}
}
else
{
return v_newNode_896_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10___redArg(size_t v_depth_909_, lean_object* v_keys_910_, lean_object* v_vals_911_, lean_object* v_i_912_, lean_object* v_entries_913_){
_start:
{
lean_object* v___x_914_; uint8_t v___x_915_; 
v___x_914_ = lean_array_get_size(v_keys_910_);
v___x_915_ = lean_nat_dec_lt(v_i_912_, v___x_914_);
if (v___x_915_ == 0)
{
lean_dec(v_i_912_);
return v_entries_913_;
}
else
{
lean_object* v_k_916_; lean_object* v_v_917_; uint64_t v___x_918_; size_t v_h_919_; size_t v___x_920_; lean_object* v___x_921_; size_t v___x_922_; size_t v___x_923_; size_t v___x_924_; size_t v_h_925_; lean_object* v___x_926_; lean_object* v___x_927_; 
v_k_916_ = lean_array_fget_borrowed(v_keys_910_, v_i_912_);
v_v_917_ = lean_array_fget_borrowed(v_vals_911_, v_i_912_);
v___x_918_ = l_Lean_Expr_hash(v_k_916_);
v_h_919_ = lean_uint64_to_usize(v___x_918_);
v___x_920_ = ((size_t)5ULL);
v___x_921_ = lean_unsigned_to_nat(1u);
v___x_922_ = ((size_t)1ULL);
v___x_923_ = lean_usize_sub(v_depth_909_, v___x_922_);
v___x_924_ = lean_usize_mul(v___x_920_, v___x_923_);
v_h_925_ = lean_usize_shift_right(v_h_919_, v___x_924_);
v___x_926_ = lean_nat_add(v_i_912_, v___x_921_);
lean_dec(v_i_912_);
lean_inc(v_v_917_);
lean_inc(v_k_916_);
v___x_927_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg(v_entries_913_, v_h_925_, v_depth_909_, v_k_916_, v_v_917_);
v_i_912_ = v___x_926_;
v_entries_913_ = v___x_927_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10___redArg___boxed(lean_object* v_depth_929_, lean_object* v_keys_930_, lean_object* v_vals_931_, lean_object* v_i_932_, lean_object* v_entries_933_){
_start:
{
size_t v_depth_boxed_934_; lean_object* v_res_935_; 
v_depth_boxed_934_ = lean_unbox_usize(v_depth_929_);
lean_dec(v_depth_929_);
v_res_935_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10___redArg(v_depth_boxed_934_, v_keys_930_, v_vals_931_, v_i_932_, v_entries_933_);
lean_dec_ref(v_vals_931_);
lean_dec_ref(v_keys_930_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg___boxed(lean_object* v_x_936_, lean_object* v_x_937_, lean_object* v_x_938_, lean_object* v_x_939_, lean_object* v_x_940_){
_start:
{
size_t v_x_13527__boxed_941_; size_t v_x_13528__boxed_942_; lean_object* v_res_943_; 
v_x_13527__boxed_941_ = lean_unbox_usize(v_x_937_);
lean_dec(v_x_937_);
v_x_13528__boxed_942_ = lean_unbox_usize(v_x_938_);
lean_dec(v_x_938_);
v_res_943_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg(v_x_936_, v_x_13527__boxed_941_, v_x_13528__boxed_942_, v_x_939_, v_x_940_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4___redArg(lean_object* v_x_944_, lean_object* v_x_945_, lean_object* v_x_946_){
_start:
{
uint64_t v___x_947_; size_t v___x_948_; size_t v___x_949_; lean_object* v___x_950_; 
v___x_947_ = l_Lean_Expr_hash(v_x_945_);
v___x_948_ = lean_uint64_to_usize(v___x_947_);
v___x_949_ = ((size_t)1ULL);
v___x_950_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg(v_x_944_, v___x_948_, v___x_949_, v_x_945_, v_x_946_);
return v___x_950_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6(uint8_t v_shouldElimFunDecls_953_, lean_object* v_i_954_, lean_object* v_as_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
lean_object* v___x_962_; uint8_t v___x_963_; 
v___x_962_ = lean_array_get_size(v_as_955_);
v___x_963_ = lean_nat_dec_lt(v_i_954_, v___x_962_);
if (v___x_963_ == 0)
{
uint8_t v_tag_964_; 
lean_dec(v_i_954_);
v_tag_964_ = 0;
struct lean_results_1 _res = {v_as_955_, v_tag_964_};
return _res;
}
else
{
lean_object* v_a_965_; lean_object* v_a_967_; 
v_a_965_ = lean_array_fget_borrowed(v_as_955_, v_i_954_);
if (lean_obj_tag(v_a_965_) == 0)
{
lean_object* v_params_980_; lean_object* v_code_981_; uint8_t v___x_982_; uint8_t v___x_983_; lean_object* v___x_984_; lean_object* v_map_985_; lean_object* v_a_987_; lean_object* v___y_993_; uint8_t v___y_994_; 
v_params_980_ = lean_ctor_get(v_a_965_, 1);
v_code_981_ = lean_ctor_get(v_a_965_, 2);
v___x_982_ = 0;
v___x_983_ = 0;
v___x_984_ = lean_st_ref_get(v___y_956_);
v_map_985_ = lean_ctor_get(v___x_984_, 0);
lean_inc_ref(v_map_985_);
lean_dec(v___x_984_);
lean_inc_ref(v_params_980_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0(v___x_982_, v___x_983_, v_params_980_, v___y_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_);
v___y_993_ = _res.v0;
v___y_994_ = _res.v1;
}
if (v___y_994_ == 0)
{
lean_object* v___y_995_; uint8_t v___y_996_; 
lean_inc_ref(v_code_981_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_953_, v_code_981_, v___y_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_);
v___y_995_ = _res.v0;
v___y_996_ = _res.v1;
}
if (v___y_996_ == 0)
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___y_999_; uint8_t v___y_1000_; 
lean_inc_ref(v_a_965_);
v___x_997_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(v___x_982_, v_a_965_, v___y_993_, v___y_995_);
lean_inc_ref(v___x_997_);
v___x_998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___lam__0(v___y_956_, v_map_985_, v___x_998_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
lean_dec_ref_known(v___x_998_, 1);
if (v___y_1000_ == 0)
{
lean_dec(v___y_999_);
v_a_967_ = v___x_997_;
goto v___jp_966_;
}
else
{
uint8_t v_tag_1001_; 
lean_dec_ref(v___x_997_);
lean_dec_ref(v_as_955_);
lean_dec(v_i_954_);
v_tag_1001_ = 1;
struct lean_results_1 _res = {v___y_999_, v_tag_1001_};
return _res;
}
}
else
{
lean_dec(v___y_993_);
lean_dec_ref(v_as_955_);
lean_dec(v_i_954_);
v_a_987_ = v___y_995_;
goto v___jp_986_;
}
}
else
{
lean_dec_ref(v_as_955_);
lean_dec(v_i_954_);
v_a_987_ = v___y_993_;
goto v___jp_986_;
}
v___jp_986_:
{
lean_object* v___x_988_; lean_object* v___y_989_; uint8_t v___y_990_; 
v___x_988_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___lam__0(v___y_956_, v_map_985_, v___x_988_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
if (v___y_990_ == 0)
{
uint8_t v_tag_991_; 
lean_dec(v___y_989_);
v_tag_991_ = 1;
struct lean_results_1 _res = {v_a_987_, v_tag_991_};
return _res;
}
else
{
uint8_t v_tag_992_; 
lean_dec_ref(v_a_987_);
v_tag_992_ = 1;
struct lean_results_1 _res = {v___y_989_, v_tag_992_};
return _res;
}
}
}
else
{
lean_object* v_code_1002_; lean_object* v___x_1003_; lean_object* v_map_1004_; lean_object* v___y_1005_; uint8_t v___y_1006_; 
v_code_1002_ = lean_ctor_get(v_a_965_, 0);
v___x_1003_ = lean_st_ref_get(v___y_956_);
v_map_1004_ = lean_ctor_get(v___x_1003_, 0);
lean_inc_ref(v_map_1004_);
lean_dec(v___x_1003_);
lean_inc_ref(v_code_1002_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_953_, v_code_1002_, v___y_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_);
v___y_1005_ = _res.v0;
v___y_1006_ = _res.v1;
}
if (v___y_1006_ == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___y_1009_; uint8_t v___y_1010_; 
lean_inc_ref(v_a_965_);
v___x_1007_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_965_, v___y_1005_);
lean_inc_ref(v___x_1007_);
v___x_1008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___lam__0(v___y_956_, v_map_1004_, v___x_1008_);
v___y_1009_ = _res.v0;
v___y_1010_ = _res.v1;
}
lean_dec_ref_known(v___x_1008_, 1);
if (v___y_1010_ == 0)
{
lean_dec(v___y_1009_);
v_a_967_ = v___x_1007_;
goto v___jp_966_;
}
else
{
uint8_t v_tag_1011_; 
lean_dec_ref(v___x_1007_);
lean_dec_ref(v_as_955_);
lean_dec(v_i_954_);
v_tag_1011_ = 1;
struct lean_results_1 _res = {v___y_1009_, v_tag_1011_};
return _res;
}
}
else
{
lean_object* v___x_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
lean_dec_ref(v_as_955_);
lean_dec(v_i_954_);
v___x_1012_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___lam__0(v___y_956_, v_map_1004_, v___x_1012_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
uint8_t v_tag_1015_; 
lean_dec(v___y_1013_);
v_tag_1015_ = 1;
struct lean_results_1 _res = {v___y_1005_, v_tag_1015_};
return _res;
}
else
{
uint8_t v_tag_1016_; 
lean_dec(v___y_1005_);
v_tag_1016_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1016_};
return _res;
}
}
}
v___jp_966_:
{
size_t v___x_968_; size_t v___x_969_; uint8_t v___x_970_; 
v___x_968_ = lean_ptr_addr(v_a_965_);
v___x_969_ = lean_ptr_addr(v_a_967_);
v___x_970_ = lean_usize_dec_eq(v___x_968_, v___x_969_);
if (v___x_970_ == 0)
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_971_ = lean_unsigned_to_nat(1u);
v___x_972_ = lean_nat_add(v_i_954_, v___x_971_);
v___x_973_ = lean_array_fset(v_as_955_, v_i_954_, v_a_967_);
lean_dec(v_i_954_);
v_i_954_ = v___x_972_;
v_as_955_ = v___x_973_;
goto _start;
}
else
{
lean_object* v___x_976_; lean_object* v___x_977_; 
lean_dec_ref(v_a_967_);
v___x_976_ = lean_unsigned_to_nat(1u);
v___x_977_ = lean_nat_add(v_i_954_, v___x_976_);
lean_dec(v_i_954_);
v_i_954_ = v___x_977_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(uint8_t v_shouldElimFunDecls_1017_, lean_object* v_code_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_){
_start:
{
switch(lean_ptr_tag(v_code_1018_))
{
case 0:
{
lean_object* v_decl_1025_; lean_object* v_k_1026_; uint8_t v___x_1027_; uint8_t v___x_1028_; lean_object* v___y_1029_; uint8_t v___y_1030_; 
v_decl_1025_ = lean_ctor_get(v_code_1018_, 0);
v_k_1026_ = lean_ctor_get(v_code_1018_, 1);
v___x_1027_ = 0;
v___x_1028_ = 0;
lean_inc_ref(v_decl_1025_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2___redArg(v___x_1027_, v___x_1028_, v_decl_1025_, v_a_1019_, v_a_1021_);
v___y_1029_ = _res.v0;
v___y_1030_ = _res.v1;
}
if (v___y_1030_ == 0)
{
lean_object* v_fvarId_1031_; lean_object* v_value_1032_; lean_object* v___y_1033_; uint8_t v___y_1034_; 
v_fvarId_1031_ = lean_ctor_get(v___y_1029_, 0);
v_value_1032_ = lean_ctor_get(v___y_1029_, 3);
lean_inc(v_value_1032_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_hasNeverExtract___redArg(v_value_1032_, v_a_1023_);
v___y_1033_ = _res.v0;
v___y_1034_ = _res.v1;
}
if (v___y_1034_ == 0)
{
uint8_t v___x_1035_; 
v___x_1035_ = lean_unbox(v___y_1033_);
lean_dec(v___y_1033_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v_map_1038_; lean_object* v___x_1039_; 
lean_inc(v_value_1032_);
v___x_1036_ = l_Lean_Compiler_LCNF_LetValue_toExpr(v___x_1027_, v_value_1032_);
v___x_1037_ = lean_st_ref_get(v_a_1019_);
v_map_1038_ = lean_ctor_get(v___x_1037_, 0);
lean_inc_ref(v_map_1038_);
lean_dec(v___x_1037_);
v___x_1039_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___redArg(v_map_1038_, v___x_1036_);
lean_dec_ref(v_map_1038_);
if (!lean_is_scalar(v___x_1039_))
{
lean_object* v_val_1081_; lean_object* v___y_1082_; uint8_t v___y_1083_; 
lean_inc_ref(v_k_1026_);
lean_dec_ref(v___x_1036_);
lean_dec_ref_known(v_code_1018_, 2);
v_val_1081_ = lean_ctor_get(v___x_1039_, 0);
lean_inc(v_val_1081_);
lean_dec_ref_known(v___x_1039_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_replaceLet___redArg(v___y_1029_, v_val_1081_, v_a_1019_, v_a_1021_);
v___y_1082_ = _res.v0;
v___y_1083_ = _res.v1;
}
if (v___y_1083_ == 0)
{
lean_dec(v___y_1082_);
v_code_1018_ = v_k_1026_;
goto _start;
}
else
{
uint8_t v_tag_1086_; 
lean_dec_ref(v_k_1026_);
v_tag_1086_ = 1;
struct lean_results_1 _res = {v___y_1082_, v_tag_1086_};
return _res;
}
}
else
{
lean_object* v___x_1040_; lean_object* v_map_1041_; lean_object* v_subst_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1080_; 
v___x_1040_ = lean_st_ref_take(v_a_1019_);
v_map_1041_ = lean_ctor_get(v___x_1040_, 0);
v_subst_1042_ = lean_ctor_get(v___x_1040_, 1);
v_isSharedCheck_1080_ = !lean_is_exclusive(v___x_1040_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1044_ = v___x_1040_;
v_isShared_1045_ = v_isSharedCheck_1080_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_subst_1042_);
lean_inc(v_map_1041_);
lean_dec(v___x_1040_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1080_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___x_1046_; lean_object* v___x_1048_; 
lean_inc(v_fvarId_1031_);
v___x_1046_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4___redArg(v_map_1041_, v___x_1036_, v_fvarId_1031_);
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 0, v___x_1046_);
v___x_1048_ = v___x_1044_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_subst_1042_);
v___x_1048_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1049_; lean_object* v___y_1050_; uint8_t v___y_1051_; 
v___x_1049_ = lean_st_ref_put(v_a_1019_, v___x_1048_);
lean_inc_ref(v_k_1026_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_1017_, v_k_1026_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v___y_1050_ = _res.v0;
v___y_1051_ = _res.v1;
}
if (v___y_1051_ == 0)
{
size_t v___x_1052_; size_t v___x_1053_; uint8_t v___x_1054_; 
v___x_1052_ = lean_ptr_addr(v_k_1026_);
v___x_1053_ = lean_ptr_addr(v___y_1050_);
v___x_1054_ = lean_usize_dec_eq(v___x_1052_, v___x_1053_);
if (v___x_1054_ == 0)
{
lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1062_; 
v_isSharedCheck_1062_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1062_ == 0)
{
lean_object* v_unused_1063_; lean_object* v_unused_1064_; 
v_unused_1063_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1063_);
v_unused_1064_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1064_);
v___x_1056_ = v_code_1018_;
v_isShared_1057_ = v_isSharedCheck_1062_;
goto v_resetjp_1055_;
}
else
{
lean_dec(v_code_1018_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1062_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1059_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 1, v___y_1050_);
lean_ctor_set(v___x_1056_, 0, v___y_1029_);
v___x_1059_ = v___x_1056_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v___y_1029_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v___y_1050_);
v___x_1059_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
uint8_t v_tag_1060_; 
v_tag_1060_ = 0;
struct lean_results_1 _res = {v___x_1059_, v_tag_1060_};
return _res;
}
}
}
else
{
size_t v___x_1065_; size_t v___x_1066_; uint8_t v___x_1067_; 
v___x_1065_ = lean_ptr_addr(v_decl_1025_);
v___x_1066_ = lean_ptr_addr(v___y_1029_);
v___x_1067_ = lean_usize_dec_eq(v___x_1065_, v___x_1066_);
if (v___x_1067_ == 0)
{
lean_object* v___x_1069_; uint8_t v_isShared_1070_; uint8_t v_isSharedCheck_1075_; 
v_isSharedCheck_1075_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1075_ == 0)
{
lean_object* v_unused_1076_; lean_object* v_unused_1077_; 
v_unused_1076_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1076_);
v_unused_1077_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1077_);
v___x_1069_ = v_code_1018_;
v_isShared_1070_ = v_isSharedCheck_1075_;
goto v_resetjp_1068_;
}
else
{
lean_dec(v_code_1018_);
v___x_1069_ = lean_box(0);
v_isShared_1070_ = v_isSharedCheck_1075_;
goto v_resetjp_1068_;
}
v_resetjp_1068_:
{
lean_object* v___x_1072_; 
if (v_isShared_1070_ == 0)
{
lean_ctor_set(v___x_1069_, 1, v___y_1050_);
lean_ctor_set(v___x_1069_, 0, v___y_1029_);
v___x_1072_ = v___x_1069_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v___y_1029_);
lean_ctor_set(v_reuseFailAlloc_1074_, 1, v___y_1050_);
v___x_1072_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
uint8_t v_tag_1073_; 
v_tag_1073_ = 0;
struct lean_results_1 _res = {v___x_1072_, v_tag_1073_};
return _res;
}
}
}
else
{
uint8_t v_tag_1078_; 
lean_dec(v___y_1050_);
lean_dec(v___y_1029_);
v_tag_1078_ = 0;
struct lean_results_1 _res = {v_code_1018_, v_tag_1078_};
return _res;
}
}
}
else
{
lean_dec(v___y_1029_);
lean_dec_ref_known(v_code_1018_, 2);
struct lean_results_1 _res = {v___y_1050_, v___y_1051_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_1087_; uint8_t v___y_1088_; 
lean_inc_ref(v_k_1026_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_1017_, v_k_1026_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
if (v___y_1088_ == 0)
{
size_t v___x_1089_; size_t v___x_1090_; uint8_t v___x_1091_; 
v___x_1089_ = lean_ptr_addr(v_k_1026_);
v___x_1090_ = lean_ptr_addr(v___y_1087_);
v___x_1091_ = lean_usize_dec_eq(v___x_1089_, v___x_1090_);
if (v___x_1091_ == 0)
{
lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1099_; 
v_isSharedCheck_1099_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1099_ == 0)
{
lean_object* v_unused_1100_; lean_object* v_unused_1101_; 
v_unused_1100_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1100_);
v_unused_1101_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1101_);
v___x_1093_ = v_code_1018_;
v_isShared_1094_ = v_isSharedCheck_1099_;
goto v_resetjp_1092_;
}
else
{
lean_dec(v_code_1018_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1099_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___x_1096_; 
if (v_isShared_1094_ == 0)
{
lean_ctor_set(v___x_1093_, 1, v___y_1087_);
lean_ctor_set(v___x_1093_, 0, v___y_1029_);
v___x_1096_ = v___x_1093_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___y_1029_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v___y_1087_);
v___x_1096_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
uint8_t v_tag_1097_; 
v_tag_1097_ = 0;
struct lean_results_1 _res = {v___x_1096_, v_tag_1097_};
return _res;
}
}
}
else
{
size_t v___x_1102_; size_t v___x_1103_; uint8_t v___x_1104_; 
v___x_1102_ = lean_ptr_addr(v_decl_1025_);
v___x_1103_ = lean_ptr_addr(v___y_1029_);
v___x_1104_ = lean_usize_dec_eq(v___x_1102_, v___x_1103_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1112_; 
v_isSharedCheck_1112_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1112_ == 0)
{
lean_object* v_unused_1113_; lean_object* v_unused_1114_; 
v_unused_1113_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1113_);
v_unused_1114_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1114_);
v___x_1106_ = v_code_1018_;
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
else
{
lean_dec(v_code_1018_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1109_; 
if (v_isShared_1107_ == 0)
{
lean_ctor_set(v___x_1106_, 1, v___y_1087_);
lean_ctor_set(v___x_1106_, 0, v___y_1029_);
v___x_1109_ = v___x_1106_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v___y_1029_);
lean_ctor_set(v_reuseFailAlloc_1111_, 1, v___y_1087_);
v___x_1109_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
uint8_t v_tag_1110_; 
v_tag_1110_ = 0;
struct lean_results_1 _res = {v___x_1109_, v_tag_1110_};
return _res;
}
}
}
else
{
uint8_t v_tag_1115_; 
lean_dec(v___y_1087_);
lean_dec(v___y_1029_);
v_tag_1115_ = 0;
struct lean_results_1 _res = {v_code_1018_, v_tag_1115_};
return _res;
}
}
}
else
{
lean_dec(v___y_1029_);
lean_dec_ref_known(v_code_1018_, 2);
struct lean_results_1 _res = {v___y_1087_, v___y_1088_};
return _res;
}
}
}
else
{
uint8_t v_tag_1116_; 
lean_dec(v___y_1029_);
lean_dec_ref_known(v_code_1018_, 2);
v_tag_1116_ = 1;
struct lean_results_1 _res = {v___y_1033_, v_tag_1116_};
return _res;
}
}
else
{
uint8_t v_tag_1117_; 
lean_dec_ref_known(v_code_1018_, 2);
v_tag_1117_ = 1;
struct lean_results_1 _res = {v___y_1029_, v_tag_1117_};
return _res;
}
}
case 1:
{
lean_object* v_decl_1118_; lean_object* v_k_1119_; lean_object* v___y_1120_; uint8_t v___y_1121_; 
v_decl_1118_ = lean_ctor_get(v_code_1018_, 0);
v_k_1119_ = lean_ctor_get(v_code_1018_, 1);
lean_inc_ref(v_decl_1118_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl(v_shouldElimFunDecls_1017_, v_decl_1118_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v___y_1120_ = _res.v0;
v___y_1121_ = _res.v1;
}
if (v___y_1121_ == 0)
{
if (v_shouldElimFunDecls_1017_ == 0)
{
lean_object* v___y_1122_; uint8_t v___y_1123_; 
lean_inc_ref(v_k_1119_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_1017_, v_k_1119_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
if (v___y_1123_ == 0)
{
size_t v___x_1124_; size_t v___x_1125_; uint8_t v___x_1126_; 
v___x_1124_ = lean_ptr_addr(v_k_1119_);
v___x_1125_ = lean_ptr_addr(v___y_1122_);
v___x_1126_ = lean_usize_dec_eq(v___x_1124_, v___x_1125_);
if (v___x_1126_ == 0)
{
lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1134_; 
v_isSharedCheck_1134_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1134_ == 0)
{
lean_object* v_unused_1135_; lean_object* v_unused_1136_; 
v_unused_1135_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1135_);
v_unused_1136_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1136_);
v___x_1128_ = v_code_1018_;
v_isShared_1129_ = v_isSharedCheck_1134_;
goto v_resetjp_1127_;
}
else
{
lean_dec(v_code_1018_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1134_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___x_1131_; 
if (v_isShared_1129_ == 0)
{
lean_ctor_set(v___x_1128_, 1, v___y_1122_);
lean_ctor_set(v___x_1128_, 0, v___y_1120_);
v___x_1131_ = v___x_1128_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v___y_1120_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v___y_1122_);
v___x_1131_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
uint8_t v_tag_1132_; 
v_tag_1132_ = 0;
struct lean_results_1 _res = {v___x_1131_, v_tag_1132_};
return _res;
}
}
}
else
{
size_t v___x_1137_; size_t v___x_1138_; uint8_t v___x_1139_; 
v___x_1137_ = lean_ptr_addr(v_decl_1118_);
v___x_1138_ = lean_ptr_addr(v___y_1120_);
v___x_1139_ = lean_usize_dec_eq(v___x_1137_, v___x_1138_);
if (v___x_1139_ == 0)
{
lean_object* v___x_1141_; uint8_t v_isShared_1142_; uint8_t v_isSharedCheck_1147_; 
v_isSharedCheck_1147_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1147_ == 0)
{
lean_object* v_unused_1148_; lean_object* v_unused_1149_; 
v_unused_1148_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1148_);
v_unused_1149_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1149_);
v___x_1141_ = v_code_1018_;
v_isShared_1142_ = v_isSharedCheck_1147_;
goto v_resetjp_1140_;
}
else
{
lean_dec(v_code_1018_);
v___x_1141_ = lean_box(0);
v_isShared_1142_ = v_isSharedCheck_1147_;
goto v_resetjp_1140_;
}
v_resetjp_1140_:
{
lean_object* v___x_1144_; 
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 1, v___y_1122_);
lean_ctor_set(v___x_1141_, 0, v___y_1120_);
v___x_1144_ = v___x_1141_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v___y_1120_);
lean_ctor_set(v_reuseFailAlloc_1146_, 1, v___y_1122_);
v___x_1144_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
uint8_t v_tag_1145_; 
v_tag_1145_ = 0;
struct lean_results_1 _res = {v___x_1144_, v_tag_1145_};
return _res;
}
}
}
else
{
uint8_t v_tag_1150_; 
lean_dec(v___y_1122_);
lean_dec(v___y_1120_);
v_tag_1150_ = 0;
struct lean_results_1 _res = {v_code_1018_, v_tag_1150_};
return _res;
}
}
}
else
{
lean_dec(v___y_1120_);
lean_dec_ref_known(v_code_1018_, 2);
struct lean_results_1 _res = {v___y_1122_, v___y_1123_};
return _res;
}
}
else
{
uint8_t v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v_map_1155_; lean_object* v___x_1156_; 
v___x_1151_ = 0;
v___x_1152_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go___closed__0));
lean_inc(v___y_1120_);
v___x_1153_ = l_Lean_Compiler_LCNF_FunDecl_toExpr(v___x_1151_, v___y_1120_, v___x_1152_);
v___x_1154_ = lean_st_ref_get(v_a_1019_);
v_map_1155_ = lean_ctor_get(v___x_1154_, 0);
lean_inc_ref(v_map_1155_);
lean_dec(v___x_1154_);
v___x_1156_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___redArg(v_map_1155_, v___x_1153_);
lean_dec_ref(v_map_1155_);
if (!lean_is_scalar(v___x_1156_))
{
lean_object* v_val_1199_; lean_object* v___y_1200_; uint8_t v___y_1201_; 
lean_inc_ref(v_k_1119_);
lean_dec_ref(v___x_1153_);
lean_dec_ref_known(v_code_1018_, 2);
v_val_1199_ = lean_ctor_get(v___x_1156_, 0);
lean_inc(v_val_1199_);
lean_dec_ref_known(v___x_1156_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CSE_replaceFun___redArg(v___y_1120_, v_val_1199_, v_a_1019_, v_a_1021_);
v___y_1200_ = _res.v0;
v___y_1201_ = _res.v1;
}
if (v___y_1201_ == 0)
{
lean_dec(v___y_1200_);
v_code_1018_ = v_k_1119_;
goto _start;
}
else
{
uint8_t v_tag_1204_; 
lean_dec_ref(v_k_1119_);
v_tag_1204_ = 1;
struct lean_results_1 _res = {v___y_1200_, v_tag_1204_};
return _res;
}
}
else
{
lean_object* v_fvarId_1157_; lean_object* v___x_1158_; lean_object* v_map_1159_; lean_object* v_subst_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1198_; 
v_fvarId_1157_ = lean_ctor_get(v___y_1120_, 0);
v___x_1158_ = lean_st_ref_take(v_a_1019_);
v_map_1159_ = lean_ctor_get(v___x_1158_, 0);
v_subst_1160_ = lean_ctor_get(v___x_1158_, 1);
v_isSharedCheck_1198_ = !lean_is_exclusive(v___x_1158_);
if (v_isSharedCheck_1198_ == 0)
{
v___x_1162_ = v___x_1158_;
v_isShared_1163_ = v_isSharedCheck_1198_;
goto v_resetjp_1161_;
}
else
{
lean_inc(v_subst_1160_);
lean_inc(v_map_1159_);
lean_dec(v___x_1158_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1198_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
lean_object* v___x_1164_; lean_object* v___x_1166_; 
lean_inc(v_fvarId_1157_);
v___x_1164_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4___redArg(v_map_1159_, v___x_1153_, v_fvarId_1157_);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 0, v___x_1164_);
v___x_1166_ = v___x_1162_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v___x_1164_);
lean_ctor_set(v_reuseFailAlloc_1197_, 1, v_subst_1160_);
v___x_1166_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
lean_object* v___x_1167_; lean_object* v___y_1168_; uint8_t v___y_1169_; 
v___x_1167_ = lean_st_ref_put(v_a_1019_, v___x_1166_);
lean_inc_ref(v_k_1119_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_1017_, v_k_1119_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v___y_1168_ = _res.v0;
v___y_1169_ = _res.v1;
}
if (v___y_1169_ == 0)
{
size_t v___x_1170_; size_t v___x_1171_; uint8_t v___x_1172_; 
v___x_1170_ = lean_ptr_addr(v_k_1119_);
v___x_1171_ = lean_ptr_addr(v___y_1168_);
v___x_1172_ = lean_usize_dec_eq(v___x_1170_, v___x_1171_);
if (v___x_1172_ == 0)
{
lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1180_; 
v_isSharedCheck_1180_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1180_ == 0)
{
lean_object* v_unused_1181_; lean_object* v_unused_1182_; 
v_unused_1181_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1181_);
v_unused_1182_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1182_);
v___x_1174_ = v_code_1018_;
v_isShared_1175_ = v_isSharedCheck_1180_;
goto v_resetjp_1173_;
}
else
{
lean_dec(v_code_1018_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1180_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1177_; 
if (v_isShared_1175_ == 0)
{
lean_ctor_set(v___x_1174_, 1, v___y_1168_);
lean_ctor_set(v___x_1174_, 0, v___y_1120_);
v___x_1177_ = v___x_1174_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___y_1120_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v___y_1168_);
v___x_1177_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
uint8_t v_tag_1178_; 
v_tag_1178_ = 0;
struct lean_results_1 _res = {v___x_1177_, v_tag_1178_};
return _res;
}
}
}
else
{
size_t v___x_1183_; size_t v___x_1184_; uint8_t v___x_1185_; 
v___x_1183_ = lean_ptr_addr(v_decl_1118_);
v___x_1184_ = lean_ptr_addr(v___y_1120_);
v___x_1185_ = lean_usize_dec_eq(v___x_1183_, v___x_1184_);
if (v___x_1185_ == 0)
{
lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1193_; 
v_isSharedCheck_1193_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1193_ == 0)
{
lean_object* v_unused_1194_; lean_object* v_unused_1195_; 
v_unused_1194_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1194_);
v_unused_1195_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1195_);
v___x_1187_ = v_code_1018_;
v_isShared_1188_ = v_isSharedCheck_1193_;
goto v_resetjp_1186_;
}
else
{
lean_dec(v_code_1018_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1193_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1190_; 
if (v_isShared_1188_ == 0)
{
lean_ctor_set(v___x_1187_, 1, v___y_1168_);
lean_ctor_set(v___x_1187_, 0, v___y_1120_);
v___x_1190_ = v___x_1187_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v___y_1120_);
lean_ctor_set(v_reuseFailAlloc_1192_, 1, v___y_1168_);
v___x_1190_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
uint8_t v_tag_1191_; 
v_tag_1191_ = 0;
struct lean_results_1 _res = {v___x_1190_, v_tag_1191_};
return _res;
}
}
}
else
{
uint8_t v_tag_1196_; 
lean_dec(v___y_1168_);
lean_dec(v___y_1120_);
v_tag_1196_ = 0;
struct lean_results_1 _res = {v_code_1018_, v_tag_1196_};
return _res;
}
}
}
else
{
lean_dec(v___y_1120_);
lean_dec_ref_known(v_code_1018_, 2);
struct lean_results_1 _res = {v___y_1168_, v___y_1169_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1205_; 
lean_dec_ref_known(v_code_1018_, 2);
v_tag_1205_ = 1;
struct lean_results_1 _res = {v___y_1120_, v_tag_1205_};
return _res;
}
}
case 2:
{
lean_object* v_decl_1206_; lean_object* v_k_1207_; lean_object* v___y_1208_; uint8_t v___y_1209_; 
v_decl_1206_ = lean_ctor_get(v_code_1018_, 0);
v_k_1207_ = lean_ctor_get(v_code_1018_, 1);
lean_inc_ref(v_decl_1206_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl(v_shouldElimFunDecls_1017_, v_decl_1206_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v___y_1208_ = _res.v0;
v___y_1209_ = _res.v1;
}
if (v___y_1209_ == 0)
{
lean_object* v___y_1210_; uint8_t v___y_1211_; 
lean_inc_ref(v_k_1207_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_1017_, v_k_1207_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v___y_1210_ = _res.v0;
v___y_1211_ = _res.v1;
}
if (v___y_1211_ == 0)
{
size_t v___x_1212_; size_t v___x_1213_; uint8_t v___x_1214_; 
v___x_1212_ = lean_ptr_addr(v_k_1207_);
v___x_1213_ = lean_ptr_addr(v___y_1210_);
v___x_1214_ = lean_usize_dec_eq(v___x_1212_, v___x_1213_);
if (v___x_1214_ == 0)
{
lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1222_; 
v_isSharedCheck_1222_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1222_ == 0)
{
lean_object* v_unused_1223_; lean_object* v_unused_1224_; 
v_unused_1223_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1223_);
v_unused_1224_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1224_);
v___x_1216_ = v_code_1018_;
v_isShared_1217_ = v_isSharedCheck_1222_;
goto v_resetjp_1215_;
}
else
{
lean_dec(v_code_1018_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1222_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
lean_object* v___x_1219_; 
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 1, v___y_1210_);
lean_ctor_set(v___x_1216_, 0, v___y_1208_);
v___x_1219_ = v___x_1216_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v___y_1208_);
lean_ctor_set(v_reuseFailAlloc_1221_, 1, v___y_1210_);
v___x_1219_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
uint8_t v_tag_1220_; 
v_tag_1220_ = 0;
struct lean_results_1 _res = {v___x_1219_, v_tag_1220_};
return _res;
}
}
}
else
{
size_t v___x_1225_; size_t v___x_1226_; uint8_t v___x_1227_; 
v___x_1225_ = lean_ptr_addr(v_decl_1206_);
v___x_1226_ = lean_ptr_addr(v___y_1208_);
v___x_1227_ = lean_usize_dec_eq(v___x_1225_, v___x_1226_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1235_; 
v_isSharedCheck_1235_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1235_ == 0)
{
lean_object* v_unused_1236_; lean_object* v_unused_1237_; 
v_unused_1236_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1236_);
v_unused_1237_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1237_);
v___x_1229_ = v_code_1018_;
v_isShared_1230_ = v_isSharedCheck_1235_;
goto v_resetjp_1228_;
}
else
{
lean_dec(v_code_1018_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1235_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v___x_1232_; 
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 1, v___y_1210_);
lean_ctor_set(v___x_1229_, 0, v___y_1208_);
v___x_1232_ = v___x_1229_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v___y_1208_);
lean_ctor_set(v_reuseFailAlloc_1234_, 1, v___y_1210_);
v___x_1232_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
uint8_t v_tag_1233_; 
v_tag_1233_ = 0;
struct lean_results_1 _res = {v___x_1232_, v_tag_1233_};
return _res;
}
}
}
else
{
uint8_t v_tag_1238_; 
lean_dec(v___y_1210_);
lean_dec(v___y_1208_);
v_tag_1238_ = 0;
struct lean_results_1 _res = {v_code_1018_, v_tag_1238_};
return _res;
}
}
}
else
{
lean_dec(v___y_1208_);
lean_dec_ref_known(v_code_1018_, 2);
struct lean_results_1 _res = {v___y_1210_, v___y_1211_};
return _res;
}
}
else
{
uint8_t v_tag_1239_; 
lean_dec_ref_known(v_code_1018_, 2);
v_tag_1239_ = 1;
struct lean_results_1 _res = {v___y_1208_, v_tag_1239_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_1240_; lean_object* v_args_1241_; uint8_t v___x_1242_; uint8_t v___x_1243_; lean_object* v___x_1244_; lean_object* v_subst_1245_; lean_object* v___x_1246_; 
v_fvarId_1240_ = lean_ctor_get(v_code_1018_, 0);
v_args_1241_ = lean_ctor_get(v_code_1018_, 1);
v___x_1242_ = 0;
v___x_1243_ = 0;
v___x_1244_ = lean_st_ref_get(v_a_1019_);
v_subst_1245_ = lean_ctor_get(v___x_1244_, 1);
lean_inc_ref(v_subst_1245_);
lean_dec(v___x_1244_);
lean_inc(v_fvarId_1240_);
v___x_1246_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_1245_, v_fvarId_1240_, v___x_1243_);
lean_dec_ref(v_subst_1245_);
if (!lean_is_scalar(v___x_1246_))
{
lean_object* v_fvarId_1247_; lean_object* v___y_1248_; uint8_t v___y_1249_; 
v_fvarId_1247_ = lean_ctor_get(v___x_1246_, 0);
lean_inc(v_fvarId_1247_);
lean_dec_ref_known(v___x_1246_, 1);
lean_inc_ref(v_args_1241_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5___redArg(v___x_1242_, v___x_1243_, v_args_1241_, v_a_1019_);
v___y_1248_ = _res.v0;
v___y_1249_ = _res.v1;
}
if (v___y_1249_ == 0)
{
uint8_t v___x_1250_; 
v___x_1250_ = l_Lean_instBEqFVarId_beq(v_fvarId_1240_, v_fvarId_1247_);
if (v___x_1250_ == 0)
{
lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1258_; 
v_isSharedCheck_1258_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1258_ == 0)
{
lean_object* v_unused_1259_; lean_object* v_unused_1260_; 
v_unused_1259_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1259_);
v_unused_1260_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1260_);
v___x_1252_ = v_code_1018_;
v_isShared_1253_ = v_isSharedCheck_1258_;
goto v_resetjp_1251_;
}
else
{
lean_dec(v_code_1018_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1258_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1255_; 
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 1, v___y_1248_);
lean_ctor_set(v___x_1252_, 0, v_fvarId_1247_);
v___x_1255_ = v___x_1252_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_fvarId_1247_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v___y_1248_);
v___x_1255_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
uint8_t v_tag_1256_; 
v_tag_1256_ = 0;
struct lean_results_1 _res = {v___x_1255_, v_tag_1256_};
return _res;
}
}
}
else
{
size_t v___x_1261_; size_t v___x_1262_; uint8_t v___x_1263_; 
v___x_1261_ = lean_ptr_addr(v_args_1241_);
v___x_1262_ = lean_ptr_addr(v___y_1248_);
v___x_1263_ = lean_usize_dec_eq(v___x_1261_, v___x_1262_);
if (v___x_1263_ == 0)
{
lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1271_; 
v_isSharedCheck_1271_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1271_ == 0)
{
lean_object* v_unused_1272_; lean_object* v_unused_1273_; 
v_unused_1272_ = lean_ctor_get(v_code_1018_, 1);
lean_dec(v_unused_1272_);
v_unused_1273_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1273_);
v___x_1265_ = v_code_1018_;
v_isShared_1266_ = v_isSharedCheck_1271_;
goto v_resetjp_1264_;
}
else
{
lean_dec(v_code_1018_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1271_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1268_; 
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 1, v___y_1248_);
lean_ctor_set(v___x_1265_, 0, v_fvarId_1247_);
v___x_1268_ = v___x_1265_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1270_; 
v_reuseFailAlloc_1270_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1270_, 0, v_fvarId_1247_);
lean_ctor_set(v_reuseFailAlloc_1270_, 1, v___y_1248_);
v___x_1268_ = v_reuseFailAlloc_1270_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
uint8_t v_tag_1269_; 
v_tag_1269_ = 0;
struct lean_results_1 _res = {v___x_1268_, v_tag_1269_};
return _res;
}
}
}
else
{
uint8_t v_tag_1274_; 
lean_dec(v___y_1248_);
lean_dec(v_fvarId_1247_);
v_tag_1274_ = 0;
struct lean_results_1 _res = {v_code_1018_, v_tag_1274_};
return _res;
}
}
}
else
{
uint8_t v_tag_1275_; 
lean_dec(v_fvarId_1247_);
lean_dec_ref_known(v_code_1018_, 2);
v_tag_1275_ = 1;
struct lean_results_1 _res = {v___y_1248_, v_tag_1275_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1018_, 2);
return l_Lean_Compiler_LCNF_mkReturnErased(v___x_1242_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
}
}
case 4:
{
lean_object* v_cases_1278_; lean_object* v_typeName_1279_; lean_object* v_resultType_1280_; lean_object* v_discr_1281_; lean_object* v_alts_1282_; lean_object* v___x_1284_; uint8_t v_isShared_1285_; uint8_t v_isSharedCheck_1321_; 
v_cases_1278_ = lean_ctor_get(v_code_1018_, 0);
lean_inc_ref(v_cases_1278_);
v_typeName_1279_ = lean_ctor_get(v_cases_1278_, 0);
v_resultType_1280_ = lean_ctor_get(v_cases_1278_, 1);
v_discr_1281_ = lean_ctor_get(v_cases_1278_, 2);
v_alts_1282_ = lean_ctor_get(v_cases_1278_, 3);
v_isSharedCheck_1321_ = !lean_is_exclusive(v_cases_1278_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1284_ = v_cases_1278_;
v_isShared_1285_ = v_isSharedCheck_1321_;
goto v_resetjp_1283_;
}
else
{
lean_inc(v_alts_1282_);
lean_inc(v_discr_1281_);
lean_inc(v_resultType_1280_);
lean_inc(v_typeName_1279_);
lean_dec(v_cases_1278_);
v___x_1284_ = lean_box(0);
v_isShared_1285_ = v_isSharedCheck_1321_;
goto v_resetjp_1283_;
}
v_resetjp_1283_:
{
uint8_t v___x_1286_; uint8_t v___x_1287_; lean_object* v___x_1288_; lean_object* v_subst_1289_; lean_object* v___x_1290_; 
v___x_1286_ = 0;
v___x_1287_ = 0;
v___x_1288_ = lean_st_ref_get(v_a_1019_);
v_subst_1289_ = lean_ctor_get(v___x_1288_, 1);
lean_inc_ref(v_subst_1289_);
lean_dec(v___x_1288_);
lean_inc(v_discr_1281_);
v___x_1290_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_1289_, v_discr_1281_, v___x_1287_);
lean_dec_ref(v_subst_1289_);
if (!lean_is_scalar(v___x_1290_))
{
lean_object* v_fvarId_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1318_; 
v_fvarId_1291_ = lean_ctor_get(v___x_1290_, 0);
v_isSharedCheck_1318_ = !lean_is_exclusive(v___x_1290_);
if (v_isSharedCheck_1318_ == 0)
{
v___x_1293_ = v___x_1290_;
v_isShared_1294_ = v_isSharedCheck_1318_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_fvarId_1291_);
lean_dec(v___x_1290_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1318_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
lean_object* v___x_1295_; lean_object* v_subst_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___y_1299_; uint8_t v___y_1300_; 
v___x_1295_ = lean_st_ref_get(v_a_1019_);
v_subst_1296_ = lean_ctor_get(v___x_1295_, 1);
lean_inc_ref(v_subst_1296_);
lean_dec(v___x_1295_);
lean_inc_ref(v_resultType_1280_);
v___x_1297_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v___x_1286_, v_subst_1296_, v___x_1287_, v_resultType_1280_);
lean_dec_ref(v_subst_1296_);
v___x_1298_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1282_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6(v_shouldElimFunDecls_1017_, v___x_1298_, v_alts_1282_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
if (v___y_1300_ == 0)
{
size_t v___x_1309_; size_t v___x_1310_; uint8_t v___x_1311_; 
v___x_1309_ = lean_ptr_addr(v_alts_1282_);
lean_dec_ref(v_alts_1282_);
v___x_1310_ = lean_ptr_addr(v___y_1299_);
v___x_1311_ = lean_usize_dec_eq(v___x_1309_, v___x_1310_);
if (v___x_1311_ == 0)
{
lean_dec(v_discr_1281_);
lean_dec_ref(v_resultType_1280_);
lean_dec_ref_known(v_code_1018_, 1);
goto v___jp_1301_;
}
else
{
size_t v___x_1312_; size_t v___x_1313_; uint8_t v___x_1314_; 
v___x_1312_ = lean_ptr_addr(v_resultType_1280_);
lean_dec_ref(v_resultType_1280_);
v___x_1313_ = lean_ptr_addr(v___x_1297_);
v___x_1314_ = lean_usize_dec_eq(v___x_1312_, v___x_1313_);
if (v___x_1314_ == 0)
{
lean_dec(v_discr_1281_);
lean_dec_ref_known(v_code_1018_, 1);
goto v___jp_1301_;
}
else
{
uint8_t v___x_1315_; 
v___x_1315_ = l_Lean_instBEqFVarId_beq(v_discr_1281_, v_fvarId_1291_);
lean_dec(v_discr_1281_);
if (v___x_1315_ == 0)
{
lean_dec_ref_known(v_code_1018_, 1);
goto v___jp_1301_;
}
else
{
uint8_t v_tag_1316_; 
lean_dec(v___y_1299_);
lean_dec_ref(v___x_1297_);
lean_del_object(v___x_1293_);
lean_dec(v_fvarId_1291_);
lean_del_object(v___x_1284_);
lean_dec(v_typeName_1279_);
v_tag_1316_ = 0;
struct lean_results_1 _res = {v_code_1018_, v_tag_1316_};
return _res;
}
}
}
v___jp_1301_:
{
lean_object* v___x_1303_; 
if (v_isShared_1285_ == 0)
{
lean_ctor_set(v___x_1284_, 3, v___y_1299_);
lean_ctor_set(v___x_1284_, 2, v_fvarId_1291_);
lean_ctor_set(v___x_1284_, 1, v___x_1297_);
v___x_1303_ = v___x_1284_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v_typeName_1279_);
lean_ctor_set(v_reuseFailAlloc_1308_, 1, v___x_1297_);
lean_ctor_set(v_reuseFailAlloc_1308_, 2, v_fvarId_1291_);
lean_ctor_set(v_reuseFailAlloc_1308_, 3, v___y_1299_);
v___x_1303_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1302_;
}
v_reusejp_1302_:
{
lean_object* v___x_1305_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set_tag(v___x_1293_, 4);
lean_ctor_set(v___x_1293_, 0, v___x_1303_);
v___x_1305_ = v___x_1293_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1303_);
v___x_1305_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
uint8_t v_tag_1306_; 
v_tag_1306_ = 0;
struct lean_results_1 _res = {v___x_1305_, v_tag_1306_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1317_; 
lean_dec_ref(v___x_1297_);
lean_del_object(v___x_1293_);
lean_dec(v_fvarId_1291_);
lean_del_object(v___x_1284_);
lean_dec_ref(v_alts_1282_);
lean_dec(v_discr_1281_);
lean_dec_ref(v_resultType_1280_);
lean_dec(v_typeName_1279_);
lean_dec_ref_known(v_code_1018_, 1);
v_tag_1317_ = 1;
struct lean_results_1 _res = {v___y_1299_, v_tag_1317_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1284_);
lean_dec_ref(v_alts_1282_);
lean_dec(v_discr_1281_);
lean_dec_ref(v_resultType_1280_);
lean_dec(v_typeName_1279_);
lean_dec_ref_known(v_code_1018_, 1);
return l_Lean_Compiler_LCNF_mkReturnErased(v___x_1286_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
}
}
}
case 5:
{
lean_object* v_fvarId_1322_; uint8_t v___x_1323_; uint8_t v___x_1324_; lean_object* v___x_1325_; lean_object* v_subst_1326_; lean_object* v___x_1327_; 
v_fvarId_1322_ = lean_ctor_get(v_code_1018_, 0);
v___x_1323_ = 0;
v___x_1324_ = 0;
v___x_1325_ = lean_st_ref_get(v_a_1019_);
v_subst_1326_ = lean_ctor_get(v___x_1325_, 1);
lean_inc_ref(v_subst_1326_);
lean_dec(v___x_1325_);
lean_inc(v_fvarId_1322_);
v___x_1327_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_subst_1326_, v_fvarId_1322_, v___x_1324_);
lean_dec_ref(v_subst_1326_);
if (!lean_is_scalar(v___x_1327_))
{
lean_object* v_fvarId_1328_; uint8_t v___x_1329_; 
v_fvarId_1328_ = lean_ctor_get(v___x_1327_, 0);
lean_inc(v_fvarId_1328_);
lean_dec_ref_known(v___x_1327_, 1);
v___x_1329_ = l_Lean_instBEqFVarId_beq(v_fvarId_1322_, v_fvarId_1328_);
if (v___x_1329_ == 0)
{
lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1337_; 
v_isSharedCheck_1337_ = !lean_is_exclusive(v_code_1018_);
if (v_isSharedCheck_1337_ == 0)
{
lean_object* v_unused_1338_; 
v_unused_1338_ = lean_ctor_get(v_code_1018_, 0);
lean_dec(v_unused_1338_);
v___x_1331_ = v_code_1018_;
v_isShared_1332_ = v_isSharedCheck_1337_;
goto v_resetjp_1330_;
}
else
{
lean_dec(v_code_1018_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1337_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___x_1334_; 
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 0, v_fvarId_1328_);
v___x_1334_ = v___x_1331_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_fvarId_1328_);
v___x_1334_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
uint8_t v_tag_1335_; 
v_tag_1335_ = 0;
struct lean_results_1 _res = {v___x_1334_, v_tag_1335_};
return _res;
}
}
}
else
{
uint8_t v_tag_1339_; 
lean_dec(v_fvarId_1328_);
v_tag_1339_ = 0;
struct lean_results_1 _res = {v_code_1018_, v_tag_1339_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1018_, 1);
return l_Lean_Compiler_LCNF_mkReturnErased(v___x_1323_, v_a_1020_, v_a_1021_, v_a_1022_, v_a_1023_);
}
}
case 6:
{
uint8_t v_tag_1342_; 
v_tag_1342_ = 0;
struct lean_results_1 _res = {v_code_1018_, v_tag_1342_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl(uint8_t v_shouldElimFunDecls_1343_, lean_object* v_decl_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_){
_start:
{
lean_object* v_params_1351_; lean_object* v_type_1352_; lean_object* v_value_1353_; uint8_t v___x_1354_; uint8_t v___x_1355_; lean_object* v___x_1356_; lean_object* v_subst_1357_; lean_object* v___x_1358_; lean_object* v___y_1359_; uint8_t v___y_1360_; 
v_params_1351_ = lean_ctor_get(v_decl_1344_, 2);
v_type_1352_ = lean_ctor_get(v_decl_1344_, 3);
v_value_1353_ = lean_ctor_get(v_decl_1344_, 4);
v___x_1354_ = 0;
v___x_1355_ = 0;
v___x_1356_ = lean_st_ref_get(v_a_1345_);
v_subst_1357_ = lean_ctor_get(v___x_1356_, 1);
lean_inc_ref(v_subst_1357_);
lean_dec(v___x_1356_);
lean_inc_ref(v_type_1352_);
v___x_1358_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v___x_1354_, v_subst_1357_, v___x_1355_, v_type_1352_);
lean_dec_ref(v_subst_1357_);
lean_inc_ref(v_params_1351_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0(v___x_1354_, v___x_1355_, v_params_1351_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
v___y_1359_ = _res.v0;
v___y_1360_ = _res.v1;
}
if (v___y_1360_ == 0)
{
lean_object* v___x_1361_; lean_object* v_map_1362_; lean_object* v___y_1363_; uint8_t v___y_1364_; 
v___x_1361_ = lean_st_ref_get(v_a_1345_);
v_map_1362_ = lean_ctor_get(v___x_1361_, 0);
lean_inc_ref(v_map_1362_);
lean_dec(v___x_1361_);
lean_inc_ref(v_value_1353_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_1343_, v_value_1353_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
v___y_1363_ = _res.v0;
v___y_1364_ = _res.v1;
}
if (v___y_1364_ == 0)
{
lean_object* v___x_1365_; lean_object* v___y_1366_; uint8_t v___y_1367_; 
lean_inc(v___y_1363_);
v___x_1365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1365_, 0, v___y_1363_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl___lam__0(v_a_1345_, v_map_1362_, v___x_1365_);
v___y_1366_ = _res.v0;
v___y_1367_ = _res.v1;
}
lean_dec_ref_known(v___x_1365_, 1);
if (v___y_1367_ == 0)
{
lean_dec(v___y_1366_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1354_, v_decl_1344_, v___x_1358_, v___y_1359_, v___y_1363_, v_a_1347_);
}
else
{
uint8_t v_tag_1370_; 
lean_dec(v___y_1363_);
lean_dec(v___y_1359_);
lean_dec_ref(v___x_1358_);
lean_dec_ref(v_decl_1344_);
v_tag_1370_ = 1;
struct lean_results_1 _res = {v___y_1366_, v_tag_1370_};
return _res;
}
}
else
{
lean_object* v___x_1371_; lean_object* v___y_1372_; uint8_t v___y_1373_; 
lean_dec(v___y_1359_);
lean_dec_ref(v___x_1358_);
lean_dec_ref(v_decl_1344_);
v___x_1371_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl___lam__0(v_a_1345_, v_map_1362_, v___x_1371_);
v___y_1372_ = _res.v0;
v___y_1373_ = _res.v1;
}
if (v___y_1373_ == 0)
{
uint8_t v_tag_1374_; 
lean_dec(v___y_1372_);
v_tag_1374_ = 1;
struct lean_results_1 _res = {v___y_1363_, v_tag_1374_};
return _res;
}
else
{
uint8_t v_tag_1375_; 
lean_dec(v___y_1363_);
v_tag_1375_ = 1;
struct lean_results_1 _res = {v___y_1372_, v_tag_1375_};
return _res;
}
}
}
else
{
uint8_t v_tag_1376_; 
lean_dec_ref(v___x_1358_);
lean_dec_ref(v_decl_1344_);
v_tag_1376_ = 1;
struct lean_results_1 _res = {v___y_1359_, v_tag_1376_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl___boxed(lean_object* v_shouldElimFunDecls_1377_, lean_object* v_decl_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_){
_start:
{
uint8_t v_shouldElimFunDecls_boxed_1385_; lean_object* v_res_1386_; 
v_shouldElimFunDecls_boxed_1385_ = lean_unbox(v_shouldElimFunDecls_1377_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl(v_shouldElimFunDecls_boxed_1385_, v_decl_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_);
v_res_1386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1386_, 0, _res.v0);
}
lean_dec(v_a_1383_);
lean_dec_ref(v_a_1382_);
lean_dec(v_a_1381_);
lean_dec_ref(v_a_1380_);
lean_dec(v_a_1379_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6___boxed(lean_object* v_shouldElimFunDecls_1387_, lean_object* v_i_1388_, lean_object* v_as_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
uint8_t v_shouldElimFunDecls_boxed_1396_; lean_object* v_res_1397_; 
v_shouldElimFunDecls_boxed_1396_ = lean_unbox(v_shouldElimFunDecls_1387_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__6(v_shouldElimFunDecls_boxed_1396_, v_i_1388_, v_as_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_);
v_res_1397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1397_, 0, _res.v0);
}
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v___y_1390_);
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go___boxed(lean_object* v_shouldElimFunDecls_1398_, lean_object* v_code_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_){
_start:
{
uint8_t v_shouldElimFunDecls_boxed_1406_; lean_object* v_res_1407_; 
v_shouldElimFunDecls_boxed_1406_ = lean_unbox(v_shouldElimFunDecls_1398_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_boxed_1406_, v_code_1399_, v_a_1400_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_);
v_res_1407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1407_, 0, _res.v0);
}
lean_dec(v_a_1404_);
lean_dec_ref(v_a_1403_);
lean_dec(v_a_1402_);
lean_dec_ref(v_a_1401_);
lean_dec(v_a_1400_);
return v_res_1407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2(uint8_t v_pu_1408_, uint8_t v_t_1409_, lean_object* v_decl_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_){
_start:
{
return l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2___redArg(v_pu_1408_, v_t_1409_, v_decl_1410_, v___y_1411_, v___y_1413_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2___boxed(lean_object* v_pu_1419_, lean_object* v_t_1420_, lean_object* v_decl_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_){
_start:
{
uint8_t v_pu_boxed_1428_; uint8_t v_t_boxed_1429_; lean_object* v_res_1430_; 
v_pu_boxed_1428_ = lean_unbox(v_pu_1419_);
v_t_boxed_1429_ = lean_unbox(v_t_1420_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normLetDecl___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__2(v_pu_boxed_1428_, v_t_boxed_1429_, v_decl_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
v_res_1430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1430_, 0, _res.v0);
}
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
lean_dec(v___y_1422_);
return v_res_1430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5(uint8_t v_pu_1431_, uint8_t v_t_1432_, lean_object* v_args_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
return l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5___redArg(v_pu_1431_, v_t_1432_, v_args_1433_, v___y_1434_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5___boxed(lean_object* v_pu_1442_, lean_object* v_t_1443_, lean_object* v_args_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_){
_start:
{
uint8_t v_pu_boxed_1451_; uint8_t v_t_boxed_1452_; lean_object* v_res_1453_; 
v_pu_boxed_1451_ = lean_unbox(v_pu_1442_);
v_t_boxed_1452_ = lean_unbox(v_t_1443_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__5(v_pu_boxed_1451_, v_t_boxed_1452_, v_args_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v_res_1453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1453_, 0, _res.v0);
}
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
lean_dec(v___y_1447_);
lean_dec_ref(v___y_1446_);
lean_dec(v___y_1445_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3(lean_object* v_00_u03b2_1454_, lean_object* v_x_1455_, lean_object* v_x_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___redArg(v_x_1455_, v_x_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3___boxed(lean_object* v_00_u03b2_1458_, lean_object* v_x_1459_, lean_object* v_x_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3(v_00_u03b2_1458_, v_x_1459_, v_x_1460_);
lean_dec_ref(v_x_1460_);
lean_dec_ref(v_x_1459_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4(lean_object* v_00_u03b2_1462_, lean_object* v_x_1463_, lean_object* v_x_1464_, lean_object* v_x_1465_){
_start:
{
lean_object* v___x_1466_; 
v___x_1466_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4___redArg(v_x_1463_, v_x_1464_, v_x_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0(uint8_t v_pu_1467_, uint8_t v_t_1468_, lean_object* v_i_1469_, lean_object* v_as_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_){
_start:
{
return l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0___redArg(v_pu_1467_, v_t_1468_, v_i_1469_, v_as_1470_, v___y_1471_, v___y_1473_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0___boxed(lean_object* v_pu_1479_, lean_object* v_t_1480_, lean_object* v_i_1481_, lean_object* v_as_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_){
_start:
{
uint8_t v_pu_boxed_1489_; uint8_t v_t_boxed_1490_; lean_object* v_res_1491_; 
v_pu_boxed_1489_ = lean_unbox(v_pu_1479_);
v_t_boxed_1490_ = lean_unbox(v_t_1480_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_goFunDecl_spec__0_spec__0(v_pu_boxed_1489_, v_t_boxed_1490_, v_i_1481_, v_as_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_);
v_res_1491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1491_, 0, _res.v0);
}
lean_dec(v___y_1487_);
lean_dec_ref(v___y_1486_);
lean_dec(v___y_1485_);
lean_dec_ref(v___y_1484_);
lean_dec(v___y_1483_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4(lean_object* v_00_u03b2_1492_, lean_object* v_x_1493_, size_t v_x_1494_, lean_object* v_x_1495_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4___redArg(v_x_1493_, v_x_1494_, v_x_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4___boxed(lean_object* v_00_u03b2_1497_, lean_object* v_x_1498_, lean_object* v_x_1499_, lean_object* v_x_1500_){
_start:
{
size_t v_x_14693__boxed_1501_; lean_object* v_res_1502_; 
v_x_14693__boxed_1501_ = lean_unbox_usize(v_x_1499_);
lean_dec(v_x_1499_);
v_res_1502_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4(v_00_u03b2_1497_, v_x_1498_, v_x_14693__boxed_1501_, v_x_1500_);
lean_dec_ref(v_x_1500_);
lean_dec_ref(v_x_1498_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6(lean_object* v_00_u03b2_1503_, lean_object* v_x_1504_, size_t v_x_1505_, size_t v_x_1506_, lean_object* v_x_1507_, lean_object* v_x_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___redArg(v_x_1504_, v_x_1505_, v_x_1506_, v_x_1507_, v_x_1508_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6___boxed(lean_object* v_00_u03b2_1510_, lean_object* v_x_1511_, lean_object* v_x_1512_, lean_object* v_x_1513_, lean_object* v_x_1514_, lean_object* v_x_1515_){
_start:
{
size_t v_x_14704__boxed_1516_; size_t v_x_14705__boxed_1517_; lean_object* v_res_1518_; 
v_x_14704__boxed_1516_ = lean_unbox_usize(v_x_1512_);
lean_dec(v_x_1512_);
v_x_14705__boxed_1517_ = lean_unbox_usize(v_x_1513_);
lean_dec(v_x_1513_);
v_res_1518_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6(v_00_u03b2_1510_, v_x_1511_, v_x_14704__boxed_1516_, v_x_14705__boxed_1517_, v_x_1514_, v_x_1515_);
return v_res_1518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1519_, lean_object* v_keys_1520_, lean_object* v_vals_1521_, lean_object* v_heq_1522_, lean_object* v_k_1523_, lean_object* v_miss_1524_, size_t v_i_1525_){
_start:
{
lean_object* v___x_1526_; 
v___x_1526_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6___redArg(v_keys_1520_, v_vals_1521_, v_k_1523_, v_miss_1524_, v_i_1525_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6___boxed(lean_object* v_00_u03b2_1527_, lean_object* v_keys_1528_, lean_object* v_vals_1529_, lean_object* v_heq_1530_, lean_object* v_k_1531_, lean_object* v_miss_1532_, lean_object* v_i_1533_){
_start:
{
size_t v_i_boxed_1534_; lean_object* v_res_1535_; 
v_i_boxed_1534_ = lean_unbox_usize(v_i_1533_);
lean_dec(v_i_1533_);
v_res_1535_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__3_spec__4_spec__6(v_00_u03b2_1527_, v_keys_1528_, v_vals_1529_, v_heq_1530_, v_k_1531_, v_miss_1532_, v_i_boxed_1534_);
lean_dec(v_miss_1532_);
lean_dec_ref(v_k_1531_);
lean_dec_ref(v_vals_1529_);
lean_dec_ref(v_keys_1528_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9(lean_object* v_00_u03b2_1536_, lean_object* v_n_1537_, lean_object* v_k_1538_, lean_object* v_v_1539_){
_start:
{
lean_object* v___x_1540_; 
v___x_1540_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9___redArg(v_n_1537_, v_k_1538_, v_v_1539_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10(lean_object* v_00_u03b2_1541_, size_t v_depth_1542_, lean_object* v_keys_1543_, lean_object* v_vals_1544_, lean_object* v_heq_1545_, lean_object* v_i_1546_, lean_object* v_entries_1547_){
_start:
{
lean_object* v___x_1548_; 
v___x_1548_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10___redArg(v_depth_1542_, v_keys_1543_, v_vals_1544_, v_i_1546_, v_entries_1547_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10___boxed(lean_object* v_00_u03b2_1549_, lean_object* v_depth_1550_, lean_object* v_keys_1551_, lean_object* v_vals_1552_, lean_object* v_heq_1553_, lean_object* v_i_1554_, lean_object* v_entries_1555_){
_start:
{
size_t v_depth_boxed_1556_; lean_object* v_res_1557_; 
v_depth_boxed_1556_ = lean_unbox_usize(v_depth_1550_);
lean_dec(v_depth_1550_);
v_res_1557_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__10(v_00_u03b2_1549_, v_depth_boxed_1556_, v_keys_1551_, v_vals_1552_, v_heq_1553_, v_i_1554_, v_entries_1555_);
lean_dec_ref(v_vals_1552_);
lean_dec_ref(v_keys_1551_);
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_1558_, lean_object* v_x_1559_, lean_object* v_x_1560_, lean_object* v_x_1561_, lean_object* v_x_1562_){
_start:
{
lean_object* v___x_1563_; 
v___x_1563_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go_spec__4_spec__6_spec__9_spec__11___redArg(v_x_1559_, v_x_1560_, v_x_1561_, v_x_1562_);
return v___x_1563_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Code_cse___closed__0(void){
_start:
{
lean_object* v___x_1564_; 
v___x_1564_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1564_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Code_cse___closed__1(void){
_start:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1565_ = lean_obj_once(&l_Lean_Compiler_LCNF_Code_cse___closed__0, &l_Lean_Compiler_LCNF_Code_cse___closed__0_once, _init_l_Lean_Compiler_LCNF_Code_cse___closed__0);
v___x_1566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1566_, 0, v___x_1565_);
return v___x_1566_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Code_cse___closed__2(void){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1567_ = lean_box(0);
v___x_1568_ = lean_unsigned_to_nat(16u);
v___x_1569_ = lean_mk_array(v___x_1568_, v___x_1567_);
return v___x_1569_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Code_cse___closed__3(void){
_start:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; 
v___x_1570_ = lean_obj_once(&l_Lean_Compiler_LCNF_Code_cse___closed__2, &l_Lean_Compiler_LCNF_Code_cse___closed__2_once, _init_l_Lean_Compiler_LCNF_Code_cse___closed__2);
v___x_1571_ = lean_unsigned_to_nat(0u);
v___x_1572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1571_);
lean_ctor_set(v___x_1572_, 1, v___x_1570_);
return v___x_1572_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Code_cse___closed__4(void){
_start:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1573_ = lean_obj_once(&l_Lean_Compiler_LCNF_Code_cse___closed__3, &l_Lean_Compiler_LCNF_Code_cse___closed__3_once, _init_l_Lean_Compiler_LCNF_Code_cse___closed__3);
v___x_1574_ = lean_obj_once(&l_Lean_Compiler_LCNF_Code_cse___closed__1, &l_Lean_Compiler_LCNF_Code_cse___closed__1_once, _init_l_Lean_Compiler_LCNF_Code_cse___closed__1);
v___x_1575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1574_);
lean_ctor_set(v___x_1575_, 1, v___x_1573_);
return v___x_1575_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_cse(uint8_t v_shouldElimFunDecls_1576_, lean_object* v_code_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___y_1585_; uint8_t v___y_1586_; 
v___x_1583_ = lean_obj_once(&l_Lean_Compiler_LCNF_Code_cse___closed__4, &l_Lean_Compiler_LCNF_Code_cse___closed__4_once, _init_l_Lean_Compiler_LCNF_Code_cse___closed__4);
v___x_1584_ = lean_st_mk_ref(v___x_1583_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_Code_cse_go(v_shouldElimFunDecls_1576_, v_code_1577_, v___x_1584_, v_a_1578_, v_a_1579_, v_a_1580_, v_a_1581_);
v___y_1585_ = _res.v0;
v___y_1586_ = _res.v1;
}
if (v___y_1586_ == 0)
{
lean_object* v___x_1587_; uint8_t v_tag_1588_; 
v___x_1587_ = lean_st_ref_get(v___x_1584_);
lean_dec(v___x_1584_);
lean_dec(v___x_1587_);
v_tag_1588_ = 0;
struct lean_results_1 _res = {v___y_1585_, v_tag_1588_};
return _res;
}
else
{
lean_dec(v___x_1584_);
struct lean_results_1 _res = {v___y_1585_, v___y_1586_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_cse___boxed(lean_object* v_shouldElimFunDecls_1589_, lean_object* v_code_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_){
_start:
{
uint8_t v_shouldElimFunDecls_boxed_1596_; lean_object* v_res_1597_; 
v_shouldElimFunDecls_boxed_1596_ = lean_unbox(v_shouldElimFunDecls_1589_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_cse(v_shouldElimFunDecls_boxed_1596_, v_code_1590_, v_a_1591_, v_a_1592_, v_a_1593_, v_a_1594_);
v_res_1597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1597_, 0, _res.v0);
}
lean_dec(v_a_1594_);
lean_dec_ref(v_a_1593_);
lean_dec(v_a_1592_);
lean_dec_ref(v_a_1591_);
return v_res_1597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0___redArg(lean_object* v_f_1598_, lean_object* v_v_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_){
_start:
{
if (lean_ptr_tag(v_v_1599_) == 0)
{
lean_object* v_code_1605_; lean_object* v___x_1607_; uint8_t v_isShared_1608_; uint8_t v_isSharedCheck_1617_; 
v_code_1605_ = lean_ctor_get(v_v_1599_, 0);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_v_1599_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1607_ = v_v_1599_;
v_isShared_1608_ = v_isSharedCheck_1617_;
goto v_resetjp_1606_;
}
else
{
lean_inc(v_code_1605_);
lean_dec(v_v_1599_);
v___x_1607_ = lean_box(0);
v_isShared_1608_ = v_isSharedCheck_1617_;
goto v_resetjp_1606_;
}
v_resetjp_1606_:
{
lean_object* v___x_1609_; 
lean_inc(v___y_1603_);
lean_inc_ref(v___y_1602_);
lean_inc(v___y_1601_);
lean_inc_ref(v___y_1600_);
v___x_1609_ = lean_apply_6(v_f_1598_, v_code_1605_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, lean_box(0));
if (lean_ptr_tag(v___x_1609_) == 0)
{
lean_object* v_a_1610_; lean_object* v___x_1612_; 
v_a_1610_ = lean_ctor_get(v___x_1609_, 0);
lean_inc(v_a_1610_);
lean_dec_ref_known(v___x_1609_, 1);
if (v_isShared_1608_ == 0)
{
lean_ctor_set(v___x_1607_, 0, v_a_1610_);
v___x_1612_ = v___x_1607_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v_a_1610_);
v___x_1612_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
uint8_t v_tag_1613_; 
v_tag_1613_ = 0;
struct lean_results_1 _res = {v___x_1612_, v_tag_1613_};
return _res;
}
}
else
{
lean_object* v_a_1615_; uint8_t v_tag_1616_; 
lean_del_object(v___x_1607_);
v_a_1615_ = lean_ctor_get(v___x_1609_, 0);
lean_inc(v_a_1615_);
lean_dec_ref_known(v___x_1609_, 1);
v_tag_1616_ = 1;
struct lean_results_1 _res = {v_a_1615_, v_tag_1616_};
return _res;
}
}
}
else
{
uint8_t v_tag_1618_; 
lean_dec_ref(v_f_1598_);
v_tag_1618_ = 0;
struct lean_results_1 _res = {v_v_1599_, v_tag_1618_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0___redArg___boxed(lean_object* v_f_1619_, lean_object* v_v_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v_res_1626_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0___redArg(v_f_1619_, v_v_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_);
v_res_1626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1626_, 0, _res.v0);
}
lean_dec(v___y_1624_);
lean_dec_ref(v___y_1623_);
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
return v_res_1626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0(uint8_t v_pu_1627_, lean_object* v_f_1628_, lean_object* v_v_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0___redArg(v_f_1628_, v_v_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0___boxed(lean_object* v_pu_1637_, lean_object* v_f_1638_, lean_object* v_v_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
uint8_t v_pu_boxed_1645_; lean_object* v_res_1646_; 
v_pu_boxed_1645_ = lean_unbox(v_pu_1637_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0(v_pu_boxed_1645_, v_f_1638_, v_v_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_);
v_res_1646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1646_, 0, _res.v0);
}
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
return v_res_1646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_cse___lam__0(uint8_t v_shouldElimFunDecls_1647_, lean_object* v_x_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
return l_Lean_Compiler_LCNF_Code_cse(v_shouldElimFunDecls_1647_, v_x_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_cse___lam__0___boxed(lean_object* v_shouldElimFunDecls_1656_, lean_object* v_x_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
uint8_t v_shouldElimFunDecls_boxed_1663_; lean_object* v_res_1664_; 
v_shouldElimFunDecls_boxed_1663_ = lean_unbox(v_shouldElimFunDecls_1656_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_cse___lam__0(v_shouldElimFunDecls_boxed_1663_, v_x_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_);
v_res_1664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1664_, 0, _res.v0);
}
lean_dec(v___y_1661_);
lean_dec_ref(v___y_1660_);
lean_dec(v___y_1659_);
lean_dec_ref(v___y_1658_);
return v_res_1664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_cse(uint8_t v_shouldElimFunDecls_1665_, lean_object* v_decl_1666_, lean_object* v_a_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_){
_start:
{
lean_object* v_toSignature_1672_; lean_object* v_value_1673_; uint8_t v_recursive_1674_; lean_object* v_inlineAttr_x3f_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1688_; 
v_toSignature_1672_ = lean_ctor_get(v_decl_1666_, 0);
v_value_1673_ = lean_ctor_get(v_decl_1666_, 1);
v_recursive_1674_ = lean_ctor_get_uint8(v_decl_1666_, sizeof(void*)*3);
v_inlineAttr_x3f_1675_ = lean_ctor_get(v_decl_1666_, 2);
v_isSharedCheck_1688_ = !lean_is_exclusive(v_decl_1666_);
if (v_isSharedCheck_1688_ == 0)
{
v___x_1677_ = v_decl_1666_;
v_isShared_1678_ = v_isSharedCheck_1688_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_inlineAttr_x3f_1675_);
lean_inc(v_value_1673_);
lean_inc(v_toSignature_1672_);
lean_dec(v_decl_1666_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1688_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1679_; lean_object* v___f_1680_; lean_object* v___y_1681_; uint8_t v___y_1682_; 
v___x_1679_ = lean_box(v_shouldElimFunDecls_1665_);
v___f_1680_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_cse___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1680_, 0, v___x_1679_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_cse_spec__0___redArg(v___f_1680_, v_value_1673_, v_a_1667_, v_a_1668_, v_a_1669_, v_a_1670_);
v___y_1681_ = _res.v0;
v___y_1682_ = _res.v1;
}
if (v___y_1682_ == 0)
{
lean_object* v___x_1684_; 
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 1, v___y_1681_);
v___x_1684_ = v___x_1677_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v_toSignature_1672_);
lean_ctor_set(v_reuseFailAlloc_1686_, 1, v___y_1681_);
lean_ctor_set(v_reuseFailAlloc_1686_, 2, v_inlineAttr_x3f_1675_);
lean_ctor_set_uint8(v_reuseFailAlloc_1686_, sizeof(void*)*3, v_recursive_1674_);
v___x_1684_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
uint8_t v_tag_1685_; 
v_tag_1685_ = 0;
struct lean_results_1 _res = {v___x_1684_, v_tag_1685_};
return _res;
}
}
else
{
uint8_t v_tag_1687_; 
lean_del_object(v___x_1677_);
lean_dec(v_inlineAttr_x3f_1675_);
lean_dec_ref(v_toSignature_1672_);
v_tag_1687_ = 1;
struct lean_results_1 _res = {v___y_1681_, v_tag_1687_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_cse___boxed(lean_object* v_shouldElimFunDecls_1689_, lean_object* v_decl_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_){
_start:
{
uint8_t v_shouldElimFunDecls_boxed_1696_; lean_object* v_res_1697_; 
v_shouldElimFunDecls_boxed_1696_ = lean_unbox(v_shouldElimFunDecls_1689_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_cse(v_shouldElimFunDecls_boxed_1696_, v_decl_1690_, v_a_1691_, v_a_1692_, v_a_1693_, v_a_1694_);
v_res_1697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1697_, 0, _res.v0);
}
lean_dec(v_a_1694_);
lean_dec_ref(v_a_1693_);
lean_dec(v_a_1692_);
lean_dec_ref(v_a_1691_);
return v_res_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cse___lam__0(uint8_t v_shouldElimFunDecls_1701_, uint8_t v_phase_1702_, lean_object* v_occurrence_1703_, lean_object* v_h_1704_){
_start:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
v___x_1705_ = ((lean_object*)(l_Lean_Compiler_LCNF_cse___lam__0___closed__1));
v___x_1706_ = lean_box(v_shouldElimFunDecls_1701_);
v___x_1707_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_cse___boxed), 7, 1);
lean_closure_set(v___x_1707_, 0, v___x_1706_);
v___x_1708_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_1705_, v_phase_1702_, v___x_1707_, v_occurrence_1703_);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cse___lam__0___boxed(lean_object* v_shouldElimFunDecls_1709_, lean_object* v_phase_1710_, lean_object* v_occurrence_1711_, lean_object* v_h_1712_){
_start:
{
uint8_t v_shouldElimFunDecls_boxed_1713_; uint8_t v_phase_boxed_1714_; lean_object* v_res_1715_; 
v_shouldElimFunDecls_boxed_1713_ = lean_unbox(v_shouldElimFunDecls_1709_);
v_phase_boxed_1714_ = lean_unbox(v_phase_1710_);
v_res_1715_ = l_Lean_Compiler_LCNF_cse___lam__0(v_shouldElimFunDecls_boxed_1713_, v_phase_boxed_1714_, v_occurrence_1711_, v_h_1712_);
return v_res_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cse(uint8_t v_phase_1716_, uint8_t v_shouldElimFunDecls_1717_, lean_object* v_occurrence_1718_){
_start:
{
lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___f_1721_; lean_object* v___x_1722_; uint8_t v___x_1723_; lean_object* v___x_1724_; 
v___x_1719_ = lean_box(v_shouldElimFunDecls_1717_);
v___x_1720_ = lean_box(v_phase_1716_);
v___f_1721_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_cse___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1721_, 0, v___x_1719_);
lean_closure_set(v___f_1721_, 1, v___x_1720_);
lean_closure_set(v___f_1721_, 2, v_occurrence_1718_);
v___x_1722_ = l_Lean_Compiler_LCNF_instInhabitedPass;
v___x_1723_ = 0;
v___x_1724_ = l_Lean_Compiler_LCNF_Phase_withPurityCheck___redArg(v___x_1722_, v_phase_1716_, v___x_1723_, v___f_1721_);
return v___x_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_cse___boxed(lean_object* v_phase_1725_, lean_object* v_shouldElimFunDecls_1726_, lean_object* v_occurrence_1727_){
_start:
{
uint8_t v_phase_boxed_1728_; uint8_t v_shouldElimFunDecls_boxed_1729_; lean_object* v_res_1730_; 
v_phase_boxed_1728_ = lean_unbox(v_phase_1725_);
v_shouldElimFunDecls_boxed_1729_ = lean_unbox(v_shouldElimFunDecls_1726_);
v_res_1730_ = l_Lean_Compiler_LCNF_cse(v_phase_boxed_1728_, v_shouldElimFunDecls_boxed_1729_, v_occurrence_1727_);
return v_res_1730_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1801_; uint8_t v___x_1802_; lean_object* v___x_1803_; 
v___x_1801_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_));
v___x_1802_ = 1;
v___x_1803_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_1801_, v___x_1802_, v___x_1803_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2____boxed(lean_object* v_a_1806_){
_start:
{
lean_object* v_res_1807_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2_();
v_res_1807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1807_, 0, _res.v0);
}
return v_res_1807_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_ToExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_NeverExtractAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_CSE(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_NeverExtractAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse = _init_l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse();
lean_mark_persistent(l_Lean_Compiler_LCNF_CSE_instMonadFVarSubstMPureFalse);
res = l___private_Lean_Compiler_LCNF_CSE_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_CSE_527537415____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_CSE(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_ToExpr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* initialize_Lean_Compiler_NeverExtractAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_CSE(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_NeverExtractAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_CSE(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_CSE(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_CSE(builtin);
}
#ifdef __cplusplus
}
#endif
