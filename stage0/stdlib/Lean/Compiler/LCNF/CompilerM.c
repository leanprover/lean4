// Lean compiler output
// Module: Lean.Compiler.LCNF.CompilerM
// Imports: public import Lean.Compiler.LCNF.LCtx public import Lean.Compiler.LCNF.ConfigOptions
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
uint8_t l_Lean_Expr_hasFVar(lean_object*);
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
lean_object* l_Lean_Expr_fvar___override(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(uint8_t, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateTypeImp(uint8_t, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateFVarImp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateResetImp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateReuseImp___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateBoxImp___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateUnboxImp___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateIsSharedImp___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addParam(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addFunDecl(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_instBEqFVarId_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_instHashableFVarId_hash___boxed(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_toConfigOptions(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_takeNewEntries___redArg(lean_object*, lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___aux__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParam(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedEnvExtension_default___redArg();
lean_object* l_Lean_Compiler_LCNF_LCtx_eraseLetDecl(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParams(uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_instInhabitedConfigOptions_default;
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_read___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_eraseCode(uint8_t, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_base_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_base_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_base_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_base_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_mono_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_mono_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_mono_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_mono_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_impure_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_impure_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_impure_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_impure_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_instInhabitedPhase_default;
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_instInhabitedPhase;
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Phase_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_instDecidableEqPhase(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instDecidableEqPhase___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Phase_toPurity(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_toPurity___boxed(lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_instInhabitedState;
static lean_once_cell_t l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1;
static const lean_closure_object l_Lean_Compiler_LCNF_instMonadCompilerM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_instMonadCompilerM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__3_value;
static const lean_closure_object l_Lean_Compiler_LCNF_instMonadCompilerM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_instMonadCompilerM___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_withPhase___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_withPhase(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getPhase(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getPurity(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inBasePhase___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inBasePhase(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM = (const lean_object*)&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_getType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "unknown free variable "};
static const lean_object* l_Lean_Compiler_LCNF_getType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_getType___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_getType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_getType___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getBinderName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findParam_x3f___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findParam_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findLetDecl_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isConstructorApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isConstructorApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_isConstructorApp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_getParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unknown parameter "};
static const lean_object* l_Lean_Compiler_LCNF_getParam___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_getParam___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_getParam___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_getParam___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getParam(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_getLetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "unknown let-declaration "};
static const lean_object* l_Lean_Compiler_LCNF_getLetDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_getLetDecl___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_getLetDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_getLetDecl___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_getFunDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "unknown local function "};
static const lean_object* l_Lean_Compiler_LCNF_getFunDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_getFunDecl___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_getFunDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_getFunDecl___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_modifyLCtx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_modifyLCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseFunDecl(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseParam(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCodeDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCodeDecls(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_erase(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_erase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go_spec__1(lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "_private.Lean.Compiler.LCNF.CompilerM.0.Lean.Compiler.LCNF.normExprImp.go"};
static const lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Compiler.LCNF.CompilerM"};
static const lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_fvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_fvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_erased_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_erased_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_instInhabitedNormFVarResult_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_instInhabitedNormFVarResult_default___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedNormFVarResult_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_instInhabitedNormFVarResult_default = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedNormFVarResult_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_instInhabitedNormFVarResult = (const lean_object*)&l_Lean_Compiler_LCNF_instInhabitedNormFVarResult_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_addSubst___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqFVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_addSubst___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_addSubst___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_addSubst___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableFVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_addSubst___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_addSubst___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___lam__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExprCore(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ensureNotAnonymous(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_y"};
static const lean_object* l_Lean_Compiler_LCNF_mkParam___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkParam___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_mkParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_mkParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 112, 10, 137, 239, 103, 163, 90)}};
static const lean_object* l_Lean_Compiler_LCNF_mkParam___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_mkParam___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkParam(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkLetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Compiler_LCNF_mkLetDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkLetDecl___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_mkLetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_mkLetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Compiler_LCNF_mkLetDecl___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_mkLetDecl___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkFunDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_f"};
static const lean_object* l_Lean_Compiler_LCNF_mkFunDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkFunDecl___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_mkFunDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_mkFunDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 65, 185, 154, 193, 83, 240, 170)}};
static const lean_object* l_Lean_Compiler_LCNF_mkFunDecl___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_mkFunDecl___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDeclErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDeclErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkReturnErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkReturnErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_update_x27(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_updateValue(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__1(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg();
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normCodeImp(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normFunDeclImp(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDeclImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCodeImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2(uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3(uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0(uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___lam__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_replaceExprFVars___redArg(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_replaceExprFVars(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_replaceFVars(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "_jp"};
static const lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 69, 15, 56, 172, 246, 212, 179)}};
static const lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshJpName___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshJpName(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getConfig(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CompilerM_run___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CompilerM_run(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg();
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Data.PersistentHashMap"};
static const lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.PersistentHashMap.find!"};
static const lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "key is not in the map"};
static const lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2;
static const lean_string_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__4_value;
static const lean_string_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__5_value;
static const lean_string_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "CacheExtension"};
static const lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__6_value;
static const lean_string_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "register"};
static const lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(68, 195, 72, 11, 109, 136, 143, 118)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value_aux_1),((lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(229, 76, 245, 57, 5, 8, 44, 184)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value_aux_2),((lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(114, 63, 216, 176, 94, 170, 18, 246)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value_aux_3),((lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(147, 186, 41, 27, 108, 56, 19, 46)}};
static const lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_register___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_register(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lean_Compiler_LCNF_Phase_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_Compiler_LCNF_Phase_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lean_Compiler_LCNF_Phase_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_base_elim___redArg(lean_object* v_base_22_){
_start:
{
lean_inc(v_base_22_);
return v_base_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_base_elim___redArg___boxed(lean_object* v_base_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Compiler_LCNF_Phase_base_elim___redArg(v_base_23_);
lean_dec(v_base_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_base_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_base_28_){
_start:
{
lean_inc(v_base_28_);
return v_base_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_base_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_base_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lean_Compiler_LCNF_Phase_base_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_base_32_);
lean_dec(v_base_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_mono_elim___redArg(lean_object* v_mono_35_){
_start:
{
lean_inc(v_mono_35_);
return v_mono_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_mono_elim___redArg___boxed(lean_object* v_mono_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Compiler_LCNF_Phase_mono_elim___redArg(v_mono_36_);
lean_dec(v_mono_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_mono_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_mono_41_){
_start:
{
lean_inc(v_mono_41_);
return v_mono_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_mono_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_mono_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lean_Compiler_LCNF_Phase_mono_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_mono_45_);
lean_dec(v_mono_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_impure_elim___redArg(lean_object* v_impure_48_){
_start:
{
lean_inc(v_impure_48_);
return v_impure_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_impure_elim___redArg___boxed(lean_object* v_impure_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_Compiler_LCNF_Phase_impure_elim___redArg(v_impure_49_);
lean_dec(v_impure_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_impure_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_impure_54_){
_start:
{
lean_inc(v_impure_54_);
return v_impure_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_impure_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_impure_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lean_Compiler_LCNF_Phase_impure_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_impure_58_);
lean_dec(v_impure_58_);
return v_res_60_;
}
}
static uint8_t _init_l_Lean_Compiler_LCNF_instInhabitedPhase_default(void){
_start:
{
uint8_t v___x_61_; 
v___x_61_ = 0;
return v___x_61_;
}
}
static uint8_t _init_l_Lean_Compiler_LCNF_instInhabitedPhase(void){
_start:
{
uint8_t v___x_62_; 
v___x_62_ = 0;
return v___x_62_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Phase_ofNat(lean_object* v_n_63_){
_start:
{
lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = lean_nat_dec_le(v_n_63_, v___x_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_66_ = lean_unsigned_to_nat(1u);
v___x_67_ = lean_nat_dec_le(v_n_63_, v___x_66_);
if (v___x_67_ == 0)
{
uint8_t v___x_68_; 
v___x_68_ = 2;
return v___x_68_;
}
else
{
uint8_t v___x_69_; 
v___x_69_ = 1;
return v___x_69_;
}
}
else
{
uint8_t v___x_70_; 
v___x_70_ = 0;
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_ofNat___boxed(lean_object* v_n_71_){
_start:
{
uint8_t v_res_72_; lean_object* v_r_73_; 
v_res_72_ = l_Lean_Compiler_LCNF_Phase_ofNat(v_n_71_);
lean_dec(v_n_71_);
v_r_73_ = lean_box(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_instDecidableEqPhase(uint8_t v_x_74_, uint8_t v_y_75_){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_76_ = lean_box(v_x_74_);
v___x_77_ = lean_obj_tag_nat(v___x_76_);
lean_dec(v___x_76_);
v___x_78_ = lean_box(v_y_75_);
v___x_79_ = lean_obj_tag_nat(v___x_78_);
lean_dec(v___x_78_);
v___x_80_ = lean_nat_dec_eq(v___x_77_, v___x_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instDecidableEqPhase___boxed(lean_object* v_x_81_, lean_object* v_y_82_){
_start:
{
uint8_t v_x_23__boxed_83_; uint8_t v_y_24__boxed_84_; uint8_t v_res_85_; lean_object* v_r_86_; 
v_x_23__boxed_83_ = lean_unbox(v_x_81_);
v_y_24__boxed_84_ = lean_unbox(v_y_82_);
v_res_85_ = l_Lean_Compiler_LCNF_instDecidableEqPhase(v_x_23__boxed_83_, v_y_24__boxed_84_);
v_r_86_ = lean_box(v_res_85_);
return v_r_86_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Phase_toPurity(uint8_t v_x_87_){
_start:
{
if (v_x_87_ == 2)
{
uint8_t v___x_88_; 
v___x_88_ = 1;
return v___x_88_;
}
else
{
uint8_t v___x_89_; 
v___x_89_ = 0;
return v___x_89_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Phase_toPurity___boxed(lean_object* v_x_90_){
_start:
{
uint8_t v_x_23__boxed_91_; uint8_t v_res_92_; lean_object* v_r_93_; 
v_x_23__boxed_91_ = lean_unbox(v_x_90_);
v_res_92_ = l_Lean_Compiler_LCNF_Phase_toPurity(v_x_23__boxed_91_);
v_r_93_ = lean_box(v_res_92_);
return v_r_93_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__0(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = lean_box(0);
v___x_95_ = lean_unsigned_to_nat(16u);
v___x_96_ = lean_mk_array(v___x_95_, v___x_94_);
return v___x_96_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__1(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = lean_obj_once(&l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__0, &l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__0_once, _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__0);
v___x_98_ = lean_unsigned_to_nat(0u);
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v___x_97_);
return v___x_99_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__2(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_100_ = lean_obj_once(&l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__1, &l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__1_once, _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__1);
v___x_101_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_101_, 0, v___x_100_);
lean_ctor_set(v___x_101_, 1, v___x_100_);
lean_ctor_set(v___x_101_, 2, v___x_100_);
lean_ctor_set(v___x_101_, 3, v___x_100_);
lean_ctor_set(v___x_101_, 4, v___x_100_);
lean_ctor_set(v___x_101_, 5, v___x_100_);
return v___x_101_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__3(void){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_102_ = lean_unsigned_to_nat(1u);
v___x_103_ = lean_obj_once(&l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__2, &l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__2_once, _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__2);
v___x_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_104_, 0, v___x_103_);
lean_ctor_set(v___x_104_, 1, v___x_102_);
return v___x_104_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default(void){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = lean_obj_once(&l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__3, &l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__3_once, _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default___closed__3);
return v___x_105_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState(void){
_start:
{
lean_object* v___x_106_; 
v___x_106_ = l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default;
return v___x_106_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default___closed__0(void){
_start:
{
lean_object* v___x_107_; uint8_t v___x_108_; lean_object* v___x_109_; 
v___x_107_ = l_Lean_Compiler_LCNF_instInhabitedConfigOptions_default;
v___x_108_ = 0;
v___x_109_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_109_, 0, v___x_107_);
lean_ctor_set_uint8(v___x_109_, sizeof(void*)*1, v___x_108_);
return v___x_109_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default(void){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = lean_obj_once(&l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default___closed__0, &l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default___closed__0_once, _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default___closed__0);
return v___x_110_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext(void){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default;
return v___x_111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0(lean_object* v_00_u03b1_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
uint8_t v_tag_119_; 
v_tag_119_ = 0;
struct lean_results_1 _res = {v___y_113_, v_tag_119_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object* v_00_u03b1_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0(v_00_u03b1_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1(lean_object* v_00_u03b1_128_, lean_object* v_00_u03b2_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v___x_137_; 
lean_inc(v___y_135_);
lean_inc_ref(v___y_134_);
lean_inc(v___y_133_);
lean_inc_ref(v___y_132_);
v___x_137_ = lean_apply_5(v___y_130_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, lean_box(0));
if (lean_ptr_tag(v___x_137_) == 0)
{
lean_object* v_a_138_; lean_object* v___x_139_; 
v_a_138_ = lean_ctor_get(v___x_137_, 0);
lean_inc(v_a_138_);
lean_dec_ref_known(v___x_137_, 1);
lean_inc(v___y_135_);
lean_inc_ref(v___y_134_);
lean_inc(v___y_133_);
lean_inc_ref(v___y_132_);
v___x_139_ = lean_apply_6(v___y_131_, v_a_138_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_139_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_139_);
lean_dec_ref(v___x_139_);
return _res;
}
else
{
lean_object* v_a_140_; uint8_t v_tag_141_; 
lean_dec_ref(v___y_131_);
v_a_140_ = lean_ctor_get(v___x_137_, 0);
lean_inc(v_a_140_);
lean_dec_ref_known(v___x_137_, 1);
v_tag_141_ = 1;
struct lean_results_1 _res = {v_a_140_, v_tag_141_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object* v_00_u03b1_142_, lean_object* v_00_u03b2_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_){
_start:
{
lean_object* v_res_151_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1(v_00_u03b1_142_, v_00_u03b2_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_);
v_res_151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_151_, 0, _res.v0);
}
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
return v_res_151_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0(void){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_instMonadEIO___redArg();
return v___x_152_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1(void){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0, &l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0_once, _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0);
v___x_154_ = l_StateRefT_x27_instMonad___redArg(v___x_153_);
return v___x_154_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instMonadCompilerM(void){
_start:
{
lean_object* v___x_159_; lean_object* v_toApplicative_160_; lean_object* v_toFunctor_161_; lean_object* v_toSeq_162_; lean_object* v_toSeqLeft_163_; lean_object* v_toSeqRight_164_; lean_object* v___f_165_; lean_object* v___f_166_; lean_object* v___f_167_; lean_object* v___f_168_; lean_object* v___x_169_; lean_object* v___f_170_; lean_object* v___f_171_; lean_object* v___f_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v_toApplicative_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_203_; 
v___x_159_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1, &l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1_once, _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1);
v_toApplicative_160_ = lean_ctor_get(v___x_159_, 0);
v_toFunctor_161_ = lean_ctor_get(v_toApplicative_160_, 0);
v_toSeq_162_ = lean_ctor_get(v_toApplicative_160_, 2);
v_toSeqLeft_163_ = lean_ctor_get(v_toApplicative_160_, 3);
v_toSeqRight_164_ = lean_ctor_get(v_toApplicative_160_, 4);
v___f_165_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__2));
v___f_166_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__3));
lean_inc_ref_n(v_toFunctor_161_, 2);
v___f_167_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_167_, 0, v_toFunctor_161_);
v___f_168_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_168_, 0, v_toFunctor_161_);
v___x_169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_169_, 0, v___f_167_);
lean_ctor_set(v___x_169_, 1, v___f_168_);
lean_inc(v_toSeqRight_164_);
v___f_170_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_170_, 0, v_toSeqRight_164_);
lean_inc(v_toSeqLeft_163_);
v___f_171_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_171_, 0, v_toSeqLeft_163_);
lean_inc(v_toSeq_162_);
v___f_172_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_172_, 0, v_toSeq_162_);
v___x_173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_173_, 0, v___x_169_);
lean_ctor_set(v___x_173_, 1, v___f_165_);
lean_ctor_set(v___x_173_, 2, v___f_172_);
lean_ctor_set(v___x_173_, 3, v___f_171_);
lean_ctor_set(v___x_173_, 4, v___f_170_);
v___x_174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_173_);
lean_ctor_set(v___x_174_, 1, v___f_166_);
v___x_175_ = l_StateRefT_x27_instMonad___redArg(v___x_174_);
v_toApplicative_176_ = lean_ctor_get(v___x_175_, 0);
v_isSharedCheck_203_ = !lean_is_exclusive(v___x_175_);
if (v_isSharedCheck_203_ == 0)
{
lean_object* v_unused_204_; 
v_unused_204_ = lean_ctor_get(v___x_175_, 1);
lean_dec(v_unused_204_);
v___x_178_ = v___x_175_;
v_isShared_179_ = v_isSharedCheck_203_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_toApplicative_176_);
lean_dec(v___x_175_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_203_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v_toFunctor_180_; lean_object* v_toSeq_181_; lean_object* v_toSeqLeft_182_; lean_object* v_toSeqRight_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_201_; 
v_toFunctor_180_ = lean_ctor_get(v_toApplicative_176_, 0);
v_toSeq_181_ = lean_ctor_get(v_toApplicative_176_, 2);
v_toSeqLeft_182_ = lean_ctor_get(v_toApplicative_176_, 3);
v_toSeqRight_183_ = lean_ctor_get(v_toApplicative_176_, 4);
v_isSharedCheck_201_ = !lean_is_exclusive(v_toApplicative_176_);
if (v_isSharedCheck_201_ == 0)
{
lean_object* v_unused_202_; 
v_unused_202_ = lean_ctor_get(v_toApplicative_176_, 1);
lean_dec(v_unused_202_);
v___x_185_ = v_toApplicative_176_;
v_isShared_186_ = v_isSharedCheck_201_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_toSeqRight_183_);
lean_inc(v_toSeqLeft_182_);
lean_inc(v_toSeq_181_);
lean_inc(v_toFunctor_180_);
lean_dec(v_toApplicative_176_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_201_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___f_187_; lean_object* v___f_188_; lean_object* v___f_189_; lean_object* v___f_190_; lean_object* v___x_191_; lean_object* v___f_192_; lean_object* v___f_193_; lean_object* v___f_194_; lean_object* v___x_196_; 
v___f_187_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__4));
v___f_188_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__5));
lean_inc_ref(v_toFunctor_180_);
v___f_189_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_189_, 0, v_toFunctor_180_);
v___f_190_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_190_, 0, v_toFunctor_180_);
v___x_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_191_, 0, v___f_189_);
lean_ctor_set(v___x_191_, 1, v___f_190_);
v___f_192_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_192_, 0, v_toSeqRight_183_);
v___f_193_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_193_, 0, v_toSeqLeft_182_);
v___f_194_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_194_, 0, v_toSeq_181_);
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 4, v___f_192_);
lean_ctor_set(v___x_185_, 3, v___f_193_);
lean_ctor_set(v___x_185_, 2, v___f_194_);
lean_ctor_set(v___x_185_, 1, v___f_187_);
lean_ctor_set(v___x_185_, 0, v___x_191_);
v___x_196_ = v___x_185_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v___f_187_);
lean_ctor_set(v_reuseFailAlloc_200_, 2, v___f_194_);
lean_ctor_set(v_reuseFailAlloc_200_, 3, v___f_193_);
lean_ctor_set(v_reuseFailAlloc_200_, 4, v___f_192_);
v___x_196_ = v_reuseFailAlloc_200_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_object* v___x_198_; 
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 1, v___f_188_);
lean_ctor_set(v___x_178_, 0, v___x_196_);
v___x_198_ = v___x_178_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_196_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v___f_188_);
v___x_198_ = v_reuseFailAlloc_199_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
return v___x_198_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_withPhase___redArg(uint8_t v_phase_205_, lean_object* v_x_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_){
_start:
{
lean_object* v_config_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v_config_212_ = lean_ctor_get(v_a_207_, 0);
lean_inc_ref(v_config_212_);
v___x_213_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_213_, 0, v_config_212_);
lean_ctor_set_uint8(v___x_213_, sizeof(void*)*1, v_phase_205_);
lean_inc(v_a_210_);
lean_inc_ref(v_a_209_);
lean_inc(v_a_208_);
v___x_214_ = lean_apply_5(v_x_206_, v___x_213_, v_a_208_, v_a_209_, v_a_210_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_214_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_214_);
lean_dec_ref(v___x_214_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___redArg___boxed(lean_object* v_phase_215_, lean_object* v_x_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
uint8_t v_phase_boxed_222_; lean_object* v_res_223_; 
v_phase_boxed_222_ = lean_unbox(v_phase_215_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_withPhase___redArg(v_phase_boxed_222_, v_x_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_a_220_);
lean_dec_ref(v_a_219_);
lean_dec(v_a_218_);
lean_dec_ref(v_a_217_);
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_withPhase(lean_object* v_00_u03b1_224_, uint8_t v_phase_225_, lean_object* v_x_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
lean_object* v_config_232_; lean_object* v___x_233_; lean_object* v___x_234_; 
v_config_232_ = lean_ctor_get(v_a_227_, 0);
lean_inc_ref(v_config_232_);
v___x_233_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_233_, 0, v_config_232_);
lean_ctor_set_uint8(v___x_233_, sizeof(void*)*1, v_phase_225_);
lean_inc(v_a_230_);
lean_inc_ref(v_a_229_);
lean_inc(v_a_228_);
v___x_234_ = lean_apply_5(v_x_226_, v___x_233_, v_a_228_, v_a_229_, v_a_230_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_234_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_234_);
lean_dec_ref(v___x_234_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___boxed(lean_object* v_00_u03b1_235_, lean_object* v_phase_236_, lean_object* v_x_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_){
_start:
{
uint8_t v_phase_boxed_243_; lean_object* v_res_244_; 
v_phase_boxed_243_ = lean_unbox(v_phase_236_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_withPhase(v_00_u03b1_235_, v_phase_boxed_243_, v_x_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_);
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
lean_dec(v_a_241_);
lean_dec_ref(v_a_240_);
lean_dec(v_a_239_);
lean_dec_ref(v_a_238_);
return v_res_244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object* v_a_245_){
_start:
{
uint8_t v_phase_247_; uint8_t v_tag_248_; lean_object* v___x_249_; 
v_phase_247_ = lean_ctor_get_uint8(v_a_245_, sizeof(void*)*1);
v_tag_248_ = 0;
v___x_249_ = lean_box(v_phase_247_);
struct lean_results_1 _res = {v___x_249_, v_tag_248_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___redArg___boxed(lean_object* v_a_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_250_);
v_res_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_252_, 0, _res.v0);
}
lean_dec_ref(v_a_250_);
return v_res_252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getPhase(lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_){
_start:
{
return l_Lean_Compiler_LCNF_getPhase___redArg(v_a_253_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___boxed(lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_){
_start:
{
lean_object* v_res_265_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase(v_a_260_, v_a_261_, v_a_262_, v_a_263_);
v_res_265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_265_, 0, _res.v0);
}
lean_dec(v_a_263_);
lean_dec_ref(v_a_262_);
lean_dec(v_a_261_);
lean_dec_ref(v_a_260_);
return v_res_265_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object* v_a_266_){
_start:
{
lean_object* v___y_268_; uint8_t v___y_269_; uint8_t v___x_270_; uint8_t v___x_271_; uint8_t v_tag_272_; lean_object* v___x_273_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_266_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
v___x_270_ = lean_unbox(v___y_268_);
lean_dec(v___y_268_);
v___x_271_ = l_Lean_Compiler_LCNF_Phase_toPurity(v___x_270_);
v_tag_272_ = 0;
v___x_273_ = lean_box(v___x_271_);
struct lean_results_1 _res = {v___x_273_, v_tag_272_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___redArg___boxed(lean_object* v_a_274_, lean_object* v_a_275_){
_start:
{
lean_object* v_res_276_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_274_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
lean_dec_ref(v_a_274_);
return v_res_276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getPurity(lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_){
_start:
{
return l_Lean_Compiler_LCNF_getPurity___redArg(v_a_277_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___boxed(lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity(v_a_284_, v_a_285_, v_a_286_, v_a_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec(v_a_285_);
lean_dec_ref(v_a_284_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inBasePhase___redArg(lean_object* v_a_290_){
_start:
{
lean_object* v___y_292_; uint8_t v___y_293_; uint8_t v___x_294_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_290_);
v___y_292_ = _res.v0;
v___y_293_ = _res.v1;
}
v___x_294_ = lean_unbox(v___y_292_);
lean_dec(v___y_292_);
if (v___x_294_ == 0)
{
uint8_t v___x_295_; uint8_t v_tag_296_; lean_object* v___x_297_; 
v___x_295_ = 1;
v_tag_296_ = 0;
v___x_297_ = lean_box(v___x_295_);
struct lean_results_1 _res = {v___x_297_, v_tag_296_};
return _res;
}
else
{
uint8_t v___x_298_; uint8_t v_tag_299_; lean_object* v___x_300_; 
v___x_298_ = 0;
v_tag_299_ = 0;
v___x_300_ = lean_box(v___x_298_);
struct lean_results_1 _res = {v___x_300_, v_tag_299_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___redArg___boxed(lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_inBasePhase___redArg(v_a_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec_ref(v_a_301_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inBasePhase(lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_){
_start:
{
return l_Lean_Compiler_LCNF_inBasePhase___redArg(v_a_304_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___boxed(lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_){
_start:
{
lean_object* v_res_316_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_inBasePhase(v_a_311_, v_a_312_, v_a_313_, v_a_314_);
v_res_316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_316_, 0, _res.v0);
}
lean_dec(v_a_314_);
lean_dec_ref(v_a_313_);
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
return v_res_316_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0(void){
_start:
{
lean_object* v___x_317_; 
v___x_317_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_317_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1(void){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_318_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0);
v___x_319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
return v___x_319_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_320_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1);
v___x_321_ = lean_unsigned_to_nat(0u);
v___x_322_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
lean_ctor_set(v___x_322_, 1, v___x_321_);
lean_ctor_set(v___x_322_, 2, v___x_321_);
lean_ctor_set(v___x_322_, 3, v___x_321_);
lean_ctor_set(v___x_322_, 4, v___x_320_);
lean_ctor_set(v___x_322_, 5, v___x_320_);
lean_ctor_set(v___x_322_, 6, v___x_320_);
lean_ctor_set(v___x_322_, 7, v___x_320_);
lean_ctor_set(v___x_322_, 8, v___x_320_);
lean_ctor_set(v___x_322_, 9, v___x_320_);
lean_ctor_set(v___x_322_, 10, v___x_320_);
return v___x_322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0(lean_object* v_msgData_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
lean_object* v___x_329_; lean_object* v_env_330_; lean_object* v___x_331_; lean_object* v___y_332_; uint8_t v___y_333_; 
v___x_329_ = lean_st_ref_get(v___y_327_);
v_env_330_ = lean_ctor_get(v___x_329_, 0);
lean_inc_ref(v_env_330_);
lean_dec(v___x_329_);
v___x_331_ = lean_st_ref_get(v___y_325_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_324_);
v___y_332_ = _res.v0;
v___y_333_ = _res.v1;
}
if (v___y_333_ == 0)
{
lean_object* v_lctx_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_347_; 
v_lctx_334_ = lean_ctor_get(v___x_331_, 0);
v_isSharedCheck_347_ = !lean_is_exclusive(v___x_331_);
if (v_isSharedCheck_347_ == 0)
{
lean_object* v_unused_348_; 
v_unused_348_ = lean_ctor_get(v___x_331_, 1);
lean_dec(v_unused_348_);
v___x_336_ = v___x_331_;
v_isShared_337_ = v_isSharedCheck_347_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_lctx_334_);
lean_dec(v___x_331_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_347_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
uint8_t v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_344_; 
v___x_338_ = lean_unbox(v___y_332_);
lean_dec(v___y_332_);
v___x_339_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_334_, v___x_338_);
lean_dec_ref(v_lctx_334_);
v___x_340_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_326_);
v___x_341_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2);
v___x_342_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_342_, 0, v_env_330_);
lean_ctor_set(v___x_342_, 1, v___x_341_);
lean_ctor_set(v___x_342_, 2, v___x_339_);
lean_ctor_set(v___x_342_, 3, v___x_340_);
if (v_isShared_337_ == 0)
{
lean_ctor_set_tag(v___x_336_, 4);
lean_ctor_set(v___x_336_, 1, v_msgData_323_);
lean_ctor_set(v___x_336_, 0, v___x_342_);
v___x_344_ = v___x_336_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_342_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_msgData_323_);
v___x_344_ = v_reuseFailAlloc_346_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
uint8_t v_tag_345_; 
v_tag_345_ = 0;
struct lean_results_1 _res = {v___x_344_, v_tag_345_};
return _res;
}
}
}
else
{
uint8_t v_tag_349_; 
lean_dec(v___x_331_);
lean_dec_ref(v_env_330_);
lean_dec_ref(v_msgData_323_);
v_tag_349_ = 1;
struct lean_results_1 _res = {v___y_332_, v_tag_349_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed(lean_object* v_msgData_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
lean_object* v_res_356_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0(v_msgData_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_);
v_res_356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_356_, 0, _res.v0);
}
lean_dec(v___y_354_);
lean_dec_ref(v___y_353_);
lean_dec(v___y_352_);
lean_dec_ref(v___y_351_);
return v_res_356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(lean_object* v_msg_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v_ref_365_; lean_object* v___x_366_; lean_object* v_env_367_; lean_object* v___x_368_; lean_object* v___y_369_; uint8_t v___y_370_; 
v_ref_365_ = lean_ctor_get(v___y_362_, 2);
v___x_366_ = lean_st_ref_get(v___y_363_);
v_env_367_ = lean_ctor_get(v___x_366_, 0);
lean_inc_ref(v_env_367_);
lean_dec(v___x_366_);
v___x_368_ = lean_st_ref_get(v___y_361_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_360_);
v___y_369_ = _res.v0;
v___y_370_ = _res.v1;
}
if (v___y_370_ == 0)
{
lean_object* v_lctx_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_385_; 
v_lctx_371_ = lean_ctor_get(v___x_368_, 0);
v_isSharedCheck_385_ = !lean_is_exclusive(v___x_368_);
if (v_isSharedCheck_385_ == 0)
{
lean_object* v_unused_386_; 
v_unused_386_ = lean_ctor_get(v___x_368_, 1);
lean_dec(v_unused_386_);
v___x_373_ = v___x_368_;
v_isShared_374_ = v_isSharedCheck_385_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_lctx_371_);
lean_dec(v___x_368_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_385_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
uint8_t v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_375_ = lean_unbox(v___y_369_);
lean_dec(v___y_369_);
v___x_376_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_371_, v___x_375_);
lean_dec_ref(v_lctx_371_);
v___x_377_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_362_);
v___x_378_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2);
v___x_379_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_379_, 0, v_env_367_);
lean_ctor_set(v___x_379_, 1, v___x_378_);
lean_ctor_set(v___x_379_, 2, v___x_376_);
lean_ctor_set(v___x_379_, 3, v___x_377_);
if (v_isShared_374_ == 0)
{
lean_ctor_set_tag(v___x_373_, 4);
lean_ctor_set(v___x_373_, 1, v_msg_359_);
lean_ctor_set(v___x_373_, 0, v___x_379_);
v___x_381_ = v___x_373_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v___x_379_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_msg_359_);
v___x_381_ = v_reuseFailAlloc_384_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
lean_object* v___x_382_; uint8_t v_tag_383_; 
lean_inc(v_ref_365_);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v_ref_365_);
lean_ctor_set(v___x_382_, 1, v___x_381_);
v_tag_383_ = 1;
struct lean_results_1 _res = {v___x_382_, v_tag_383_};
return _res;
}
}
}
else
{
uint8_t v_tag_387_; 
lean_dec(v___x_368_);
lean_dec_ref(v_env_367_);
lean_dec_ref(v_msg_359_);
v_tag_387_ = 1;
struct lean_results_1 _res = {v___y_369_, v_tag_387_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg___boxed(lean_object* v_msg_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
lean_object* v_res_394_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v_msg_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_);
v_res_394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_394_, 0, _res.v0);
}
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
return v_res_394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1(lean_object* v_00_u03b1_395_, lean_object* v_msg_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_){
_start:
{
return l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v_msg_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___boxed(lean_object* v_00_u03b1_404_, lean_object* v_msg_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_){
_start:
{
lean_object* v_res_411_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1(v_00_u03b1_404_, v_msg_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v_res_411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_411_, 0, _res.v0);
}
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec(v___y_407_);
lean_dec_ref(v___y_406_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(lean_object* v_a_412_, lean_object* v_x_413_){
_start:
{
if (!lean_is_scalar(v_x_413_))
{
lean_object* v_key_415_; lean_object* v_value_416_; lean_object* v_tail_417_; uint8_t v___x_418_; 
v_key_415_ = lean_ctor_get(v_x_413_, 0);
v_value_416_ = lean_ctor_get(v_x_413_, 1);
v_tail_417_ = lean_ctor_get(v_x_413_, 2);
v___x_418_ = l_Lean_instBEqFVarId_beq(v_key_415_, v_a_412_);
if (v___x_418_ == 0)
{
v_x_413_ = v_tail_417_;
goto _start;
}
else
{
lean_object* v___x_420_; 
lean_inc(v_value_416_);
v___x_420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_420_, 0, v_value_416_);
return v___x_420_;
}
}
else
{
lean_object* v___x_414_; 
v___x_414_ = lean_box(0);
return v___x_414_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg___boxed(lean_object* v_a_421_, lean_object* v_x_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(v_a_421_, v_x_422_);
lean_dec(v_x_422_);
lean_dec(v_a_421_);
return v_res_423_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(lean_object* v_m_424_, lean_object* v_a_425_){
_start:
{
lean_object* v_buckets_426_; lean_object* v___x_427_; uint64_t v___x_428_; uint64_t v___x_429_; uint64_t v___x_430_; uint64_t v_fold_431_; uint64_t v___x_432_; uint64_t v___x_433_; uint64_t v___x_434_; size_t v___x_435_; size_t v___x_436_; size_t v___x_437_; size_t v___x_438_; size_t v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
v_buckets_426_ = lean_ctor_get(v_m_424_, 1);
v___x_427_ = lean_array_get_size(v_buckets_426_);
v___x_428_ = l_Lean_instHashableFVarId_hash(v_a_425_);
v___x_429_ = 32ULL;
v___x_430_ = lean_uint64_shift_right(v___x_428_, v___x_429_);
v_fold_431_ = lean_uint64_xor(v___x_428_, v___x_430_);
v___x_432_ = 16ULL;
v___x_433_ = lean_uint64_shift_right(v_fold_431_, v___x_432_);
v___x_434_ = lean_uint64_xor(v_fold_431_, v___x_433_);
v___x_435_ = lean_uint64_to_usize(v___x_434_);
v___x_436_ = lean_usize_of_nat(v___x_427_);
v___x_437_ = ((size_t)1ULL);
v___x_438_ = lean_usize_sub(v___x_436_, v___x_437_);
v___x_439_ = lean_usize_land(v___x_435_, v___x_438_);
v___x_440_ = lean_array_uget_borrowed(v_buckets_426_, v___x_439_);
v___x_441_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(v_a_425_, v___x_440_);
return v___x_441_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg___boxed(lean_object* v_m_442_, lean_object* v_a_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_m_442_, v_a_443_);
lean_dec(v_a_443_);
lean_dec_ref(v_m_442_);
return v_res_444_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getType___closed__1(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = ((lean_object*)(l_Lean_Compiler_LCNF_getType___closed__0));
v___x_447_ = l_Lean_stringToMessageData(v___x_446_);
return v___x_447_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getType(lean_object* v_fvarId_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
lean_object* v___x_454_; lean_object* v_lctx_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_496_; 
v___x_454_ = lean_st_ref_get(v_a_450_);
v_lctx_455_ = lean_ctor_get(v___x_454_, 0);
v_isSharedCheck_496_ = !lean_is_exclusive(v___x_454_);
if (v_isSharedCheck_496_ == 0)
{
lean_object* v_unused_497_; 
v_unused_497_ = lean_ctor_get(v___x_454_, 1);
lean_dec(v_unused_497_);
v___x_457_ = v___x_454_;
v_isShared_458_ = v_isSharedCheck_496_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_lctx_455_);
lean_dec(v___x_454_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_496_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___y_459_; uint8_t v___y_460_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_449_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
lean_object* v___y_462_; lean_object* v___y_475_; lean_object* v___y_484_; uint8_t v___x_492_; 
v___x_492_ = lean_unbox(v___y_459_);
if (v___x_492_ == 0)
{
lean_object* v_letDeclsPure_493_; 
v_letDeclsPure_493_ = lean_ctor_get(v_lctx_455_, 2);
lean_inc_ref(v_letDeclsPure_493_);
v___y_484_ = v_letDeclsPure_493_;
goto v___jp_483_;
}
else
{
lean_object* v_letDeclsImpure_494_; 
v_letDeclsImpure_494_ = lean_ctor_get(v_lctx_455_, 3);
lean_inc_ref(v_letDeclsImpure_494_);
v___y_484_ = v_letDeclsImpure_494_;
goto v___jp_483_;
}
v___jp_461_:
{
lean_object* v___x_463_; 
v___x_463_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_462_, v_fvarId_448_);
lean_dec_ref(v___y_462_);
if (lean_obj_tag(v___x_463_) == 1)
{
lean_object* v_val_464_; lean_object* v_type_465_; uint8_t v_tag_466_; 
lean_del_object(v___x_457_);
lean_dec(v_fvarId_448_);
v_val_464_ = lean_ctor_get(v___x_463_, 0);
lean_inc(v_val_464_);
lean_dec_ref_known(v___x_463_, 1);
v_type_465_ = lean_ctor_get(v_val_464_, 3);
lean_inc_ref(v_type_465_);
lean_dec(v_val_464_);
v_tag_466_ = 0;
struct lean_results_1 _res = {v_type_465_, v_tag_466_};
return _res;
}
else
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_470_; 
lean_dec(v___x_463_);
v___x_467_ = lean_obj_once(&l_Lean_Compiler_LCNF_getType___closed__1, &l_Lean_Compiler_LCNF_getType___closed__1_once, _init_l_Lean_Compiler_LCNF_getType___closed__1);
v___x_468_ = l_Lean_MessageData_ofName(v_fvarId_448_);
if (v_isShared_458_ == 0)
{
lean_ctor_set_tag(v___x_457_, 8);
lean_ctor_set(v___x_457_, 1, v___x_468_);
lean_ctor_set(v___x_457_, 0, v___x_467_);
v___x_470_ = v___x_457_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v___x_467_);
lean_ctor_set(v_reuseFailAlloc_473_, 1, v___x_468_);
v___x_470_ = v_reuseFailAlloc_473_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
return l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_470_, v_a_449_, v_a_450_, v_a_451_, v_a_452_);
}
}
}
v___jp_474_:
{
lean_object* v___x_476_; 
v___x_476_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_475_, v_fvarId_448_);
lean_dec_ref(v___y_475_);
if (lean_obj_tag(v___x_476_) == 1)
{
lean_object* v_val_477_; lean_object* v_type_478_; uint8_t v_tag_479_; 
lean_dec(v___y_459_);
lean_del_object(v___x_457_);
lean_dec_ref(v_lctx_455_);
lean_dec(v_fvarId_448_);
v_val_477_ = lean_ctor_get(v___x_476_, 0);
lean_inc(v_val_477_);
lean_dec_ref_known(v___x_476_, 1);
v_type_478_ = lean_ctor_get(v_val_477_, 2);
lean_inc_ref(v_type_478_);
lean_dec(v_val_477_);
v_tag_479_ = 0;
struct lean_results_1 _res = {v_type_478_, v_tag_479_};
return _res;
}
else
{
uint8_t v___x_480_; 
lean_dec(v___x_476_);
v___x_480_ = lean_unbox(v___y_459_);
lean_dec(v___y_459_);
if (v___x_480_ == 0)
{
lean_object* v_funDeclsPure_481_; 
v_funDeclsPure_481_ = lean_ctor_get(v_lctx_455_, 4);
lean_inc_ref(v_funDeclsPure_481_);
lean_dec_ref(v_lctx_455_);
v___y_462_ = v_funDeclsPure_481_;
goto v___jp_461_;
}
else
{
lean_object* v_funDeclsImpure_482_; 
v_funDeclsImpure_482_ = lean_ctor_get(v_lctx_455_, 5);
lean_inc_ref(v_funDeclsImpure_482_);
lean_dec_ref(v_lctx_455_);
v___y_462_ = v_funDeclsImpure_482_;
goto v___jp_461_;
}
}
}
v___jp_483_:
{
lean_object* v___x_485_; 
v___x_485_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_484_, v_fvarId_448_);
lean_dec_ref(v___y_484_);
if (lean_obj_tag(v___x_485_) == 1)
{
lean_object* v_val_486_; lean_object* v_type_487_; uint8_t v_tag_488_; 
lean_dec(v___y_459_);
lean_del_object(v___x_457_);
lean_dec_ref(v_lctx_455_);
lean_dec(v_fvarId_448_);
v_val_486_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_val_486_);
lean_dec_ref_known(v___x_485_, 1);
v_type_487_ = lean_ctor_get(v_val_486_, 2);
lean_inc_ref(v_type_487_);
lean_dec(v_val_486_);
v_tag_488_ = 0;
struct lean_results_1 _res = {v_type_487_, v_tag_488_};
return _res;
}
else
{
uint8_t v___x_489_; 
lean_dec(v___x_485_);
v___x_489_ = lean_unbox(v___y_459_);
if (v___x_489_ == 0)
{
lean_object* v_paramsPure_490_; 
v_paramsPure_490_ = lean_ctor_get(v_lctx_455_, 0);
lean_inc_ref(v_paramsPure_490_);
v___y_475_ = v_paramsPure_490_;
goto v___jp_474_;
}
else
{
lean_object* v_paramsImpure_491_; 
v_paramsImpure_491_ = lean_ctor_get(v_lctx_455_, 1);
lean_inc_ref(v_paramsImpure_491_);
v___y_475_ = v_paramsImpure_491_;
goto v___jp_474_;
}
}
}
}
else
{
uint8_t v_tag_495_; 
lean_del_object(v___x_457_);
lean_dec_ref(v_lctx_455_);
lean_dec(v_fvarId_448_);
v_tag_495_ = 1;
struct lean_results_1 _res = {v___y_459_, v_tag_495_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getType___boxed(lean_object* v_fvarId_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
lean_dec(v_a_502_);
lean_dec_ref(v_a_501_);
lean_dec(v_a_500_);
lean_dec_ref(v_a_499_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0(lean_object* v_00_u03b2_505_, lean_object* v_m_506_, lean_object* v_a_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_m_506_, v_a_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___boxed(lean_object* v_00_u03b2_509_, lean_object* v_m_510_, lean_object* v_a_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0(v_00_u03b2_509_, v_m_510_, v_a_511_);
lean_dec(v_a_511_);
lean_dec_ref(v_m_510_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0(lean_object* v_00_u03b2_513_, lean_object* v_a_514_, lean_object* v_x_515_){
_start:
{
lean_object* v___x_516_; 
v___x_516_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(v_a_514_, v_x_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___boxed(lean_object* v_00_u03b2_517_, lean_object* v_a_518_, lean_object* v_x_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0(v_00_u03b2_517_, v_a_518_, v_x_519_);
lean_dec(v_x_519_);
lean_dec(v_a_518_);
return v_res_520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getBinderName(lean_object* v_fvarId_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_){
_start:
{
lean_object* v___x_527_; lean_object* v_lctx_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_569_; 
v___x_527_ = lean_st_ref_get(v_a_523_);
v_lctx_528_ = lean_ctor_get(v___x_527_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v___x_527_);
if (v_isSharedCheck_569_ == 0)
{
lean_object* v_unused_570_; 
v_unused_570_ = lean_ctor_get(v___x_527_, 1);
lean_dec(v_unused_570_);
v___x_530_ = v___x_527_;
v_isShared_531_ = v_isSharedCheck_569_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_lctx_528_);
lean_dec(v___x_527_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_569_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___y_532_; uint8_t v___y_533_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_522_);
v___y_532_ = _res.v0;
v___y_533_ = _res.v1;
}
if (v___y_533_ == 0)
{
lean_object* v___y_535_; lean_object* v___y_548_; lean_object* v___y_557_; uint8_t v___x_565_; 
v___x_565_ = lean_unbox(v___y_532_);
if (v___x_565_ == 0)
{
lean_object* v_letDeclsPure_566_; 
v_letDeclsPure_566_ = lean_ctor_get(v_lctx_528_, 2);
lean_inc_ref(v_letDeclsPure_566_);
v___y_557_ = v_letDeclsPure_566_;
goto v___jp_556_;
}
else
{
lean_object* v_letDeclsImpure_567_; 
v_letDeclsImpure_567_ = lean_ctor_get(v_lctx_528_, 3);
lean_inc_ref(v_letDeclsImpure_567_);
v___y_557_ = v_letDeclsImpure_567_;
goto v___jp_556_;
}
v___jp_534_:
{
lean_object* v___x_536_; 
v___x_536_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_535_, v_fvarId_521_);
lean_dec_ref(v___y_535_);
if (lean_obj_tag(v___x_536_) == 1)
{
lean_object* v_val_537_; lean_object* v_binderName_538_; uint8_t v_tag_539_; 
lean_del_object(v___x_530_);
lean_dec(v_fvarId_521_);
v_val_537_ = lean_ctor_get(v___x_536_, 0);
lean_inc(v_val_537_);
lean_dec_ref_known(v___x_536_, 1);
v_binderName_538_ = lean_ctor_get(v_val_537_, 1);
lean_inc(v_binderName_538_);
lean_dec(v_val_537_);
v_tag_539_ = 0;
struct lean_results_1 _res = {v_binderName_538_, v_tag_539_};
return _res;
}
else
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_543_; 
lean_dec(v___x_536_);
v___x_540_ = lean_obj_once(&l_Lean_Compiler_LCNF_getType___closed__1, &l_Lean_Compiler_LCNF_getType___closed__1_once, _init_l_Lean_Compiler_LCNF_getType___closed__1);
v___x_541_ = l_Lean_MessageData_ofName(v_fvarId_521_);
if (v_isShared_531_ == 0)
{
lean_ctor_set_tag(v___x_530_, 8);
lean_ctor_set(v___x_530_, 1, v___x_541_);
lean_ctor_set(v___x_530_, 0, v___x_540_);
v___x_543_ = v___x_530_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v___x_540_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v___x_541_);
v___x_543_ = v_reuseFailAlloc_546_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_543_, v_a_522_, v_a_523_, v_a_524_, v_a_525_);
}
}
}
v___jp_547_:
{
lean_object* v___x_549_; 
v___x_549_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_548_, v_fvarId_521_);
lean_dec_ref(v___y_548_);
if (lean_obj_tag(v___x_549_) == 1)
{
lean_object* v_val_550_; lean_object* v_binderName_551_; uint8_t v_tag_552_; 
lean_dec(v___y_532_);
lean_del_object(v___x_530_);
lean_dec_ref(v_lctx_528_);
lean_dec(v_fvarId_521_);
v_val_550_ = lean_ctor_get(v___x_549_, 0);
lean_inc(v_val_550_);
lean_dec_ref_known(v___x_549_, 1);
v_binderName_551_ = lean_ctor_get(v_val_550_, 1);
lean_inc(v_binderName_551_);
lean_dec(v_val_550_);
v_tag_552_ = 0;
struct lean_results_1 _res = {v_binderName_551_, v_tag_552_};
return _res;
}
else
{
uint8_t v___x_553_; 
lean_dec(v___x_549_);
v___x_553_ = lean_unbox(v___y_532_);
lean_dec(v___y_532_);
if (v___x_553_ == 0)
{
lean_object* v_funDeclsPure_554_; 
v_funDeclsPure_554_ = lean_ctor_get(v_lctx_528_, 4);
lean_inc_ref(v_funDeclsPure_554_);
lean_dec_ref(v_lctx_528_);
v___y_535_ = v_funDeclsPure_554_;
goto v___jp_534_;
}
else
{
lean_object* v_funDeclsImpure_555_; 
v_funDeclsImpure_555_ = lean_ctor_get(v_lctx_528_, 5);
lean_inc_ref(v_funDeclsImpure_555_);
lean_dec_ref(v_lctx_528_);
v___y_535_ = v_funDeclsImpure_555_;
goto v___jp_534_;
}
}
}
v___jp_556_:
{
lean_object* v___x_558_; 
v___x_558_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_557_, v_fvarId_521_);
lean_dec_ref(v___y_557_);
if (lean_obj_tag(v___x_558_) == 1)
{
lean_object* v_val_559_; lean_object* v_binderName_560_; uint8_t v_tag_561_; 
lean_dec(v___y_532_);
lean_del_object(v___x_530_);
lean_dec_ref(v_lctx_528_);
lean_dec(v_fvarId_521_);
v_val_559_ = lean_ctor_get(v___x_558_, 0);
lean_inc(v_val_559_);
lean_dec_ref_known(v___x_558_, 1);
v_binderName_560_ = lean_ctor_get(v_val_559_, 1);
lean_inc(v_binderName_560_);
lean_dec(v_val_559_);
v_tag_561_ = 0;
struct lean_results_1 _res = {v_binderName_560_, v_tag_561_};
return _res;
}
else
{
uint8_t v___x_562_; 
lean_dec(v___x_558_);
v___x_562_ = lean_unbox(v___y_532_);
if (v___x_562_ == 0)
{
lean_object* v_paramsPure_563_; 
v_paramsPure_563_ = lean_ctor_get(v_lctx_528_, 0);
lean_inc_ref(v_paramsPure_563_);
v___y_548_ = v_paramsPure_563_;
goto v___jp_547_;
}
else
{
lean_object* v_paramsImpure_564_; 
v_paramsImpure_564_ = lean_ctor_get(v_lctx_528_, 1);
lean_inc_ref(v_paramsImpure_564_);
v___y_548_ = v_paramsImpure_564_;
goto v___jp_547_;
}
}
}
}
else
{
uint8_t v_tag_568_; 
lean_del_object(v___x_530_);
lean_dec_ref(v_lctx_528_);
lean_dec(v_fvarId_521_);
v_tag_568_ = 1;
struct lean_results_1 _res = {v___y_532_, v_tag_568_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getBinderName___boxed(lean_object* v_fvarId_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_){
_start:
{
lean_object* v_res_577_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getBinderName(v_fvarId_571_, v_a_572_, v_a_573_, v_a_574_, v_a_575_);
v_res_577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_577_, 0, _res.v0);
}
lean_dec(v_a_575_);
lean_dec_ref(v_a_574_);
lean_dec(v_a_573_);
lean_dec_ref(v_a_572_);
return v_res_577_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findParam_x3f___redArg(uint8_t v_pu_578_, lean_object* v_fvarId_579_, lean_object* v_a_580_){
_start:
{
lean_object* v___x_582_; lean_object* v___y_584_; 
v___x_582_ = lean_st_ref_get(v_a_580_);
if (v_pu_578_ == 0)
{
lean_object* v_lctx_587_; lean_object* v_paramsPure_588_; 
v_lctx_587_ = lean_ctor_get(v___x_582_, 0);
lean_inc_ref(v_lctx_587_);
lean_dec(v___x_582_);
v_paramsPure_588_ = lean_ctor_get(v_lctx_587_, 0);
lean_inc_ref(v_paramsPure_588_);
lean_dec_ref(v_lctx_587_);
v___y_584_ = v_paramsPure_588_;
goto v___jp_583_;
}
else
{
lean_object* v_lctx_589_; lean_object* v_paramsImpure_590_; 
v_lctx_589_ = lean_ctor_get(v___x_582_, 0);
lean_inc_ref(v_lctx_589_);
lean_dec(v___x_582_);
v_paramsImpure_590_ = lean_ctor_get(v_lctx_589_, 1);
lean_inc_ref(v_paramsImpure_590_);
lean_dec_ref(v_lctx_589_);
v___y_584_ = v_paramsImpure_590_;
goto v___jp_583_;
}
v___jp_583_:
{
lean_object* v___x_585_; uint8_t v_tag_586_; 
v___x_585_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_584_, v_fvarId_579_);
lean_dec_ref(v___y_584_);
v_tag_586_ = 0;
struct lean_results_1 _res = {v___x_585_, v_tag_586_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___redArg___boxed(lean_object* v_pu_591_, lean_object* v_fvarId_592_, lean_object* v_a_593_, lean_object* v_a_594_){
_start:
{
uint8_t v_pu_boxed_595_; lean_object* v_res_596_; 
v_pu_boxed_595_ = lean_unbox(v_pu_591_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_boxed_595_, v_fvarId_592_, v_a_593_);
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
lean_dec(v_a_593_);
lean_dec(v_fvarId_592_);
return v_res_596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findParam_x3f(uint8_t v_pu_597_, lean_object* v_fvarId_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_){
_start:
{
return l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_597_, v_fvarId_598_, v_a_600_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___boxed(lean_object* v_pu_606_, lean_object* v_fvarId_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
uint8_t v_pu_boxed_613_; lean_object* v_res_614_; 
v_pu_boxed_613_ = lean_unbox(v_pu_606_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findParam_x3f(v_pu_boxed_613_, v_fvarId_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
lean_dec(v_a_611_);
lean_dec_ref(v_a_610_);
lean_dec(v_a_609_);
lean_dec_ref(v_a_608_);
lean_dec(v_fvarId_607_);
return v_res_614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t v_pu_615_, lean_object* v_fvarId_616_, lean_object* v_a_617_){
_start:
{
lean_object* v___x_619_; lean_object* v___y_621_; 
v___x_619_ = lean_st_ref_get(v_a_617_);
if (v_pu_615_ == 0)
{
lean_object* v_lctx_624_; lean_object* v_letDeclsPure_625_; 
v_lctx_624_ = lean_ctor_get(v___x_619_, 0);
lean_inc_ref(v_lctx_624_);
lean_dec(v___x_619_);
v_letDeclsPure_625_ = lean_ctor_get(v_lctx_624_, 2);
lean_inc_ref(v_letDeclsPure_625_);
lean_dec_ref(v_lctx_624_);
v___y_621_ = v_letDeclsPure_625_;
goto v___jp_620_;
}
else
{
lean_object* v_lctx_626_; lean_object* v_letDeclsImpure_627_; 
v_lctx_626_ = lean_ctor_get(v___x_619_, 0);
lean_inc_ref(v_lctx_626_);
lean_dec(v___x_619_);
v_letDeclsImpure_627_ = lean_ctor_get(v_lctx_626_, 3);
lean_inc_ref(v_letDeclsImpure_627_);
lean_dec_ref(v_lctx_626_);
v___y_621_ = v_letDeclsImpure_627_;
goto v___jp_620_;
}
v___jp_620_:
{
lean_object* v___x_622_; uint8_t v_tag_623_; 
v___x_622_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_621_, v_fvarId_616_);
lean_dec_ref(v___y_621_);
v_tag_623_ = 0;
struct lean_results_1 _res = {v___x_622_, v_tag_623_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg___boxed(lean_object* v_pu_628_, lean_object* v_fvarId_629_, lean_object* v_a_630_, lean_object* v_a_631_){
_start:
{
uint8_t v_pu_boxed_632_; lean_object* v_res_633_; 
v_pu_boxed_632_ = lean_unbox(v_pu_628_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_boxed_632_, v_fvarId_629_, v_a_630_);
v_res_633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_633_, 0, _res.v0);
}
lean_dec(v_a_630_);
lean_dec(v_fvarId_629_);
return v_res_633_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findLetDecl_x3f(uint8_t v_pu_634_, lean_object* v_fvarId_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_){
_start:
{
return l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_634_, v_fvarId_635_, v_a_637_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___boxed(lean_object* v_pu_643_, lean_object* v_fvarId_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
uint8_t v_pu_boxed_650_; lean_object* v_res_651_; 
v_pu_boxed_650_ = lean_unbox(v_pu_643_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f(v_pu_boxed_650_, v_fvarId_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_);
v_res_651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_651_, 0, _res.v0);
}
lean_dec(v_a_648_);
lean_dec_ref(v_a_647_);
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec(v_fvarId_644_);
return v_res_651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t v_pu_652_, lean_object* v_fvarId_653_, lean_object* v_a_654_){
_start:
{
lean_object* v___x_656_; lean_object* v___y_658_; 
v___x_656_ = lean_st_ref_get(v_a_654_);
if (v_pu_652_ == 0)
{
lean_object* v_lctx_661_; lean_object* v_funDeclsPure_662_; 
v_lctx_661_ = lean_ctor_get(v___x_656_, 0);
lean_inc_ref(v_lctx_661_);
lean_dec(v___x_656_);
v_funDeclsPure_662_ = lean_ctor_get(v_lctx_661_, 4);
lean_inc_ref(v_funDeclsPure_662_);
lean_dec_ref(v_lctx_661_);
v___y_658_ = v_funDeclsPure_662_;
goto v___jp_657_;
}
else
{
lean_object* v_lctx_663_; lean_object* v_funDeclsImpure_664_; 
v_lctx_663_ = lean_ctor_get(v___x_656_, 0);
lean_inc_ref(v_lctx_663_);
lean_dec(v___x_656_);
v_funDeclsImpure_664_ = lean_ctor_get(v_lctx_663_, 5);
lean_inc_ref(v_funDeclsImpure_664_);
lean_dec_ref(v_lctx_663_);
v___y_658_ = v_funDeclsImpure_664_;
goto v___jp_657_;
}
v___jp_657_:
{
lean_object* v___x_659_; uint8_t v_tag_660_; 
v___x_659_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_658_, v_fvarId_653_);
lean_dec_ref(v___y_658_);
v_tag_660_ = 0;
struct lean_results_1 _res = {v___x_659_, v_tag_660_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg___boxed(lean_object* v_pu_665_, lean_object* v_fvarId_666_, lean_object* v_a_667_, lean_object* v_a_668_){
_start:
{
uint8_t v_pu_boxed_669_; lean_object* v_res_670_; 
v_pu_boxed_669_ = lean_unbox(v_pu_665_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_boxed_669_, v_fvarId_666_, v_a_667_);
v_res_670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_670_, 0, _res.v0);
}
lean_dec(v_a_667_);
lean_dec(v_fvarId_666_);
return v_res_670_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f(uint8_t v_pu_671_, lean_object* v_fvarId_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
return l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_671_, v_fvarId_672_, v_a_674_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___boxed(lean_object* v_pu_680_, lean_object* v_fvarId_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_){
_start:
{
uint8_t v_pu_boxed_687_; lean_object* v_res_688_; 
v_pu_boxed_687_ = lean_unbox(v_pu_680_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f(v_pu_boxed_687_, v_fvarId_681_, v_a_682_, v_a_683_, v_a_684_, v_a_685_);
v_res_688_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_688_, 0, _res.v0);
}
lean_dec(v_a_685_);
lean_dec_ref(v_a_684_);
lean_dec(v_a_683_);
lean_dec_ref(v_a_682_);
lean_dec(v_fvarId_681_);
return v_res_688_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t v_pu_689_, lean_object* v_fvarId_690_, lean_object* v_a_691_){
_start:
{
lean_object* v___y_693_; uint8_t v___y_694_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_689_, v_fvarId_690_, v_a_691_);
v___y_693_ = _res.v0;
v___y_694_ = _res.v1;
}
if (lean_obj_tag(v___y_693_) == 1)
{
lean_object* v_val_695_; lean_object* v___x_697_; uint8_t v_isShared_698_; uint8_t v_isSharedCheck_704_; 
v_val_695_ = lean_ctor_get(v___y_693_, 0);
v_isSharedCheck_704_ = !lean_is_exclusive(v___y_693_);
if (v_isSharedCheck_704_ == 0)
{
v___x_697_ = v___y_693_;
v_isShared_698_ = v_isSharedCheck_704_;
goto v_resetjp_696_;
}
else
{
lean_inc(v_val_695_);
lean_dec(v___y_693_);
v___x_697_ = lean_box(0);
v_isShared_698_ = v_isSharedCheck_704_;
goto v_resetjp_696_;
}
v_resetjp_696_:
{
lean_object* v_value_699_; lean_object* v___x_701_; 
v_value_699_ = lean_ctor_get(v_val_695_, 3);
lean_inc(v_value_699_);
lean_dec(v_val_695_);
if (v_isShared_698_ == 0)
{
lean_ctor_set(v___x_697_, 0, v_value_699_);
v___x_701_ = v___x_697_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_value_699_);
v___x_701_ = v_reuseFailAlloc_703_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
uint8_t v_tag_702_; 
v_tag_702_ = 0;
struct lean_results_1 _res = {v___x_701_, v_tag_702_};
return _res;
}
}
}
else
{
lean_object* v___x_705_; uint8_t v_tag_706_; 
lean_dec(v___y_693_);
v___x_705_ = lean_box(0);
v_tag_706_ = 0;
struct lean_results_1 _res = {v___x_705_, v_tag_706_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg___boxed(lean_object* v_pu_707_, lean_object* v_fvarId_708_, lean_object* v_a_709_, lean_object* v_a_710_){
_start:
{
uint8_t v_pu_boxed_711_; lean_object* v_res_712_; 
v_pu_boxed_711_ = lean_unbox(v_pu_707_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v_pu_boxed_711_, v_fvarId_708_, v_a_709_);
v_res_712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_712_, 0, _res.v0);
}
lean_dec(v_a_709_);
lean_dec(v_fvarId_708_);
return v_res_712_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f(uint8_t v_pu_713_, lean_object* v_fvarId_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
return l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v_pu_713_, v_fvarId_714_, v_a_716_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___boxed(lean_object* v_pu_722_, lean_object* v_fvarId_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_){
_start:
{
uint8_t v_pu_boxed_729_; lean_object* v_res_730_; 
v_pu_boxed_729_ = lean_unbox(v_pu_722_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f(v_pu_boxed_729_, v_fvarId_723_, v_a_724_, v_a_725_, v_a_726_, v_a_727_);
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
lean_dec(v_a_727_);
lean_dec_ref(v_a_726_);
lean_dec(v_a_725_);
lean_dec_ref(v_a_724_);
lean_dec(v_fvarId_723_);
return v_res_730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isConstructorApp___redArg(lean_object* v_fvarId_731_, lean_object* v_a_732_, lean_object* v_a_733_){
_start:
{
uint8_t v___x_739_; lean_object* v___y_740_; uint8_t v___y_741_; 
v___x_739_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_739_, v_fvarId_731_, v_a_732_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
if (v___y_741_ == 0)
{
if (lean_obj_tag(v___y_740_) == 1)
{
lean_object* v_val_742_; 
v_val_742_ = lean_ctor_get(v___y_740_, 0);
lean_inc(v_val_742_);
lean_dec_ref_known(v___y_740_, 1);
if (lean_obj_tag(v_val_742_) == 3)
{
lean_object* v_declName_743_; lean_object* v___x_744_; lean_object* v_env_749_; uint8_t v___x_750_; lean_object* v___x_751_; 
v_declName_743_ = lean_ctor_get(v_val_742_, 0);
lean_inc(v_declName_743_);
lean_dec_ref_known(v_val_742_, 3);
v___x_744_ = lean_st_ref_get(v_a_733_);
v_env_749_ = lean_ctor_get(v___x_744_, 0);
lean_inc_ref(v_env_749_);
lean_dec(v___x_744_);
v___x_750_ = 0;
v___x_751_ = l_Lean_Environment_find_x3f(v_env_749_, v_declName_743_, v___x_750_);
lean_dec(v_declName_743_);
lean_dec_ref(v_env_749_);
if (lean_obj_tag(v___x_751_) == 1)
{
lean_object* v_val_752_; 
v_val_752_ = lean_ctor_get(v___x_751_, 0);
lean_inc(v_val_752_);
lean_dec_ref_known(v___x_751_, 1);
if (lean_obj_tag(v_val_752_) == 6)
{
uint8_t v___x_753_; uint8_t v_tag_754_; lean_object* v___x_755_; 
lean_dec_ref_known(v_val_752_, 1);
v___x_753_ = 1;
v_tag_754_ = 0;
v___x_755_ = lean_box(v___x_753_);
struct lean_results_1 _res = {v___x_755_, v_tag_754_};
return _res;
}
else
{
lean_dec(v_val_752_);
goto v___jp_745_;
}
}
else
{
lean_dec(v___x_751_);
goto v___jp_745_;
}
v___jp_745_:
{
uint8_t v___x_746_; uint8_t v_tag_747_; lean_object* v___x_748_; 
v___x_746_ = 0;
v_tag_747_ = 0;
v___x_748_ = lean_box(v___x_746_);
struct lean_results_1 _res = {v___x_748_, v_tag_747_};
return _res;
}
}
else
{
lean_dec(v_val_742_);
goto v___jp_735_;
}
}
else
{
lean_dec(v___y_740_);
goto v___jp_735_;
}
}
else
{
uint8_t v_tag_756_; 
v_tag_756_ = 1;
struct lean_results_1 _res = {v___y_740_, v_tag_756_};
return _res;
}
v___jp_735_:
{
uint8_t v___x_736_; uint8_t v_tag_737_; lean_object* v___x_738_; 
v___x_736_ = 0;
v_tag_737_ = 0;
v___x_738_ = lean_box(v___x_736_);
struct lean_results_1 _res = {v___x_738_, v_tag_737_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___redArg___boxed(lean_object* v_fvarId_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_){
_start:
{
lean_object* v_res_761_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isConstructorApp___redArg(v_fvarId_757_, v_a_758_, v_a_759_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec(v_a_759_);
lean_dec(v_a_758_);
lean_dec(v_fvarId_757_);
return v_res_761_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isConstructorApp(lean_object* v_fvarId_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_){
_start:
{
return l_Lean_Compiler_LCNF_isConstructorApp___redArg(v_fvarId_762_, v_a_764_, v_a_766_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___boxed(lean_object* v_fvarId_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_){
_start:
{
lean_object* v_res_776_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isConstructorApp(v_fvarId_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_);
v_res_776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_776_, 0, _res.v0);
}
lean_dec(v_a_774_);
lean_dec_ref(v_a_773_);
lean_dec(v_a_772_);
lean_dec_ref(v_a_771_);
lean_dec(v_fvarId_770_);
return v_res_776_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(lean_object* v_arg_777_, lean_object* v_a_778_, lean_object* v_a_779_){
_start:
{
if (lean_obj_tag(v_arg_777_) == 1)
{
lean_object* v_fvarId_781_; 
v_fvarId_781_ = lean_ctor_get(v_arg_777_, 0);
return l_Lean_Compiler_LCNF_isConstructorApp___redArg(v_fvarId_781_, v_a_778_, v_a_779_);
}
else
{
uint8_t v___x_784_; uint8_t v_tag_785_; lean_object* v___x_786_; 
v___x_784_ = 0;
v_tag_785_ = 0;
v___x_786_ = lean_box(v___x_784_);
struct lean_results_1 _res = {v___x_786_, v_tag_785_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg___boxed(lean_object* v_arg_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_){
_start:
{
lean_object* v_res_791_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(v_arg_787_, v_a_788_, v_a_789_);
v_res_791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_791_, 0, _res.v0);
}
lean_dec(v_a_789_);
lean_dec(v_a_788_);
lean_dec(v_arg_787_);
return v_res_791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_isConstructorApp(uint8_t v_pu_792_, lean_object* v_arg_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_){
_start:
{
return l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(v_arg_793_, v_a_795_, v_a_797_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___boxed(lean_object* v_pu_801_, lean_object* v_arg_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_){
_start:
{
uint8_t v_pu_boxed_808_; lean_object* v_res_809_; 
v_pu_boxed_808_ = lean_unbox(v_pu_801_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_isConstructorApp(v_pu_boxed_808_, v_arg_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_);
v_res_809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_809_, 0, _res.v0);
}
lean_dec(v_a_806_);
lean_dec_ref(v_a_805_);
lean_dec(v_a_804_);
lean_dec_ref(v_a_803_);
lean_dec(v_arg_802_);
return v_res_809_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getParam___closed__1(void){
_start:
{
lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_811_ = ((lean_object*)(l_Lean_Compiler_LCNF_getParam___closed__0));
v___x_812_ = l_Lean_stringToMessageData(v___x_811_);
return v___x_812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getParam(uint8_t v_pu_813_, lean_object* v_fvarId_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_){
_start:
{
lean_object* v___y_820_; uint8_t v___y_821_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_813_, v_fvarId_814_, v_a_816_);
v___y_820_ = _res.v0;
v___y_821_ = _res.v1;
}
if (lean_obj_tag(v___y_820_) == 1)
{
lean_object* v_val_822_; uint8_t v_tag_823_; 
lean_dec(v_fvarId_814_);
v_val_822_ = lean_ctor_get(v___y_820_, 0);
lean_inc(v_val_822_);
lean_dec_ref_known(v___y_820_, 1);
v_tag_823_ = 0;
struct lean_results_1 _res = {v_val_822_, v_tag_823_};
return _res;
}
else
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
lean_dec(v___y_820_);
v___x_824_ = lean_obj_once(&l_Lean_Compiler_LCNF_getParam___closed__1, &l_Lean_Compiler_LCNF_getParam___closed__1_once, _init_l_Lean_Compiler_LCNF_getParam___closed__1);
v___x_825_ = l_Lean_MessageData_ofName(v_fvarId_814_);
v___x_826_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_826_, 0, v___x_824_);
lean_ctor_set(v___x_826_, 1, v___x_825_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_826_, v_a_815_, v_a_816_, v_a_817_, v_a_818_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getParam___boxed(lean_object* v_pu_829_, lean_object* v_fvarId_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_){
_start:
{
uint8_t v_pu_boxed_836_; lean_object* v_res_837_; 
v_pu_boxed_836_ = lean_unbox(v_pu_829_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getParam(v_pu_boxed_836_, v_fvarId_830_, v_a_831_, v_a_832_, v_a_833_, v_a_834_);
v_res_837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_837_, 0, _res.v0);
}
lean_dec(v_a_834_);
lean_dec_ref(v_a_833_);
lean_dec(v_a_832_);
lean_dec_ref(v_a_831_);
return v_res_837_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getLetDecl___closed__1(void){
_start:
{
lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_839_ = ((lean_object*)(l_Lean_Compiler_LCNF_getLetDecl___closed__0));
v___x_840_ = l_Lean_stringToMessageData(v___x_839_);
return v___x_840_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getLetDecl(uint8_t v_pu_841_, lean_object* v_fvarId_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_){
_start:
{
lean_object* v___y_848_; uint8_t v___y_849_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_841_, v_fvarId_842_, v_a_844_);
v___y_848_ = _res.v0;
v___y_849_ = _res.v1;
}
if (lean_obj_tag(v___y_848_) == 1)
{
lean_object* v_val_850_; uint8_t v_tag_851_; 
lean_dec(v_fvarId_842_);
v_val_850_ = lean_ctor_get(v___y_848_, 0);
lean_inc(v_val_850_);
lean_dec_ref_known(v___y_848_, 1);
v_tag_851_ = 0;
struct lean_results_1 _res = {v_val_850_, v_tag_851_};
return _res;
}
else
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
lean_dec(v___y_848_);
v___x_852_ = lean_obj_once(&l_Lean_Compiler_LCNF_getLetDecl___closed__1, &l_Lean_Compiler_LCNF_getLetDecl___closed__1_once, _init_l_Lean_Compiler_LCNF_getLetDecl___closed__1);
v___x_853_ = l_Lean_MessageData_ofName(v_fvarId_842_);
v___x_854_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_854_, 0, v___x_852_);
lean_ctor_set(v___x_854_, 1, v___x_853_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_854_, v_a_843_, v_a_844_, v_a_845_, v_a_846_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getLetDecl___boxed(lean_object* v_pu_857_, lean_object* v_fvarId_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_){
_start:
{
uint8_t v_pu_boxed_864_; lean_object* v_res_865_; 
v_pu_boxed_864_ = lean_unbox(v_pu_857_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getLetDecl(v_pu_boxed_864_, v_fvarId_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_);
v_res_865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_865_, 0, _res.v0);
}
lean_dec(v_a_862_);
lean_dec_ref(v_a_861_);
lean_dec(v_a_860_);
lean_dec_ref(v_a_859_);
return v_res_865_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getFunDecl___closed__1(void){
_start:
{
lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_867_ = ((lean_object*)(l_Lean_Compiler_LCNF_getFunDecl___closed__0));
v___x_868_ = l_Lean_stringToMessageData(v___x_867_);
return v___x_868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getFunDecl(uint8_t v_pu_869_, lean_object* v_fvarId_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
lean_object* v___y_876_; uint8_t v___y_877_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_869_, v_fvarId_870_, v_a_872_);
v___y_876_ = _res.v0;
v___y_877_ = _res.v1;
}
if (lean_obj_tag(v___y_876_) == 1)
{
lean_object* v_val_878_; uint8_t v_tag_879_; 
lean_dec(v_fvarId_870_);
v_val_878_ = lean_ctor_get(v___y_876_, 0);
lean_inc(v_val_878_);
lean_dec_ref_known(v___y_876_, 1);
v_tag_879_ = 0;
struct lean_results_1 _res = {v_val_878_, v_tag_879_};
return _res;
}
else
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
lean_dec(v___y_876_);
v___x_880_ = lean_obj_once(&l_Lean_Compiler_LCNF_getFunDecl___closed__1, &l_Lean_Compiler_LCNF_getFunDecl___closed__1_once, _init_l_Lean_Compiler_LCNF_getFunDecl___closed__1);
v___x_881_ = l_Lean_MessageData_ofName(v_fvarId_870_);
v___x_882_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_882_, 0, v___x_880_);
lean_ctor_set(v___x_882_, 1, v___x_881_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_882_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getFunDecl___boxed(lean_object* v_pu_885_, lean_object* v_fvarId_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_){
_start:
{
uint8_t v_pu_boxed_892_; lean_object* v_res_893_; 
v_pu_boxed_892_ = lean_unbox(v_pu_885_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getFunDecl(v_pu_boxed_892_, v_fvarId_886_, v_a_887_, v_a_888_, v_a_889_, v_a_890_);
v_res_893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_893_, 0, _res.v0);
}
lean_dec(v_a_890_);
lean_dec_ref(v_a_889_);
lean_dec(v_a_888_);
lean_dec_ref(v_a_887_);
return v_res_893_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_modifyLCtx___redArg(lean_object* v_f_894_, lean_object* v_a_895_){
_start:
{
lean_object* v___x_897_; lean_object* v_lctx_898_; lean_object* v_nextIdx_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_910_; 
v___x_897_ = lean_st_ref_take(v_a_895_);
v_lctx_898_ = lean_ctor_get(v___x_897_, 0);
v_nextIdx_899_ = lean_ctor_get(v___x_897_, 1);
v_isSharedCheck_910_ = !lean_is_exclusive(v___x_897_);
if (v_isSharedCheck_910_ == 0)
{
v___x_901_ = v___x_897_;
v_isShared_902_ = v_isSharedCheck_910_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_nextIdx_899_);
lean_inc(v_lctx_898_);
lean_dec(v___x_897_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_910_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_906_; 
v___x_903_ = lean_box(0);
v___x_904_ = lean_apply_1(v_f_894_, v_lctx_898_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 0, v___x_904_);
v___x_906_ = v___x_901_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v___x_904_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v_nextIdx_899_);
v___x_906_ = v_reuseFailAlloc_909_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
lean_object* v___x_907_; uint8_t v_tag_908_; 
v___x_907_ = lean_st_ref_put(v_a_895_, v___x_906_);
v_tag_908_ = 0;
struct lean_results_1 _res = {v___x_903_, v_tag_908_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___redArg___boxed(lean_object* v_f_911_, lean_object* v_a_912_, lean_object* v_a_913_){
_start:
{
lean_object* v_res_914_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_modifyLCtx___redArg(v_f_911_, v_a_912_);
v_res_914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_914_, 0, _res.v0);
}
lean_dec(v_a_912_);
return v_res_914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_modifyLCtx(lean_object* v_f_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
lean_object* v___x_921_; lean_object* v_lctx_922_; lean_object* v_nextIdx_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_934_; 
v___x_921_ = lean_st_ref_take(v_a_917_);
v_lctx_922_ = lean_ctor_get(v___x_921_, 0);
v_nextIdx_923_ = lean_ctor_get(v___x_921_, 1);
v_isSharedCheck_934_ = !lean_is_exclusive(v___x_921_);
if (v_isSharedCheck_934_ == 0)
{
v___x_925_ = v___x_921_;
v_isShared_926_ = v_isSharedCheck_934_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_nextIdx_923_);
lean_inc(v_lctx_922_);
lean_dec(v___x_921_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_934_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_930_; 
v___x_927_ = lean_box(0);
v___x_928_ = lean_apply_1(v_f_915_, v_lctx_922_);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 0, v___x_928_);
v___x_930_ = v___x_925_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v___x_928_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_nextIdx_923_);
v___x_930_ = v_reuseFailAlloc_933_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
lean_object* v___x_931_; uint8_t v_tag_932_; 
v___x_931_ = lean_st_ref_put(v_a_917_, v___x_930_);
v_tag_932_ = 0;
struct lean_results_1 _res = {v___x_927_, v_tag_932_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___boxed(lean_object* v_f_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_){
_start:
{
lean_object* v_res_941_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_modifyLCtx(v_f_935_, v_a_936_, v_a_937_, v_a_938_, v_a_939_);
v_res_941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_941_, 0, _res.v0);
}
lean_dec(v_a_939_);
lean_dec_ref(v_a_938_);
lean_dec(v_a_937_);
lean_dec_ref(v_a_936_);
return v_res_941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t v_pu_942_, lean_object* v_decl_943_, lean_object* v_a_944_){
_start:
{
lean_object* v___x_946_; lean_object* v_lctx_947_; lean_object* v_nextIdx_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_959_; 
v___x_946_ = lean_st_ref_take(v_a_944_);
v_lctx_947_ = lean_ctor_get(v___x_946_, 0);
v_nextIdx_948_ = lean_ctor_get(v___x_946_, 1);
v_isSharedCheck_959_ = !lean_is_exclusive(v___x_946_);
if (v_isSharedCheck_959_ == 0)
{
v___x_950_ = v___x_946_;
v_isShared_951_ = v_isSharedCheck_959_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_nextIdx_948_);
lean_inc(v_lctx_947_);
lean_dec(v___x_946_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_959_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_955_; 
v___x_952_ = lean_box(0);
v___x_953_ = l_Lean_Compiler_LCNF_LCtx_eraseLetDecl(v_pu_942_, v_lctx_947_, v_decl_943_);
if (v_isShared_951_ == 0)
{
lean_ctor_set(v___x_950_, 0, v___x_953_);
v___x_955_ = v___x_950_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v___x_953_);
lean_ctor_set(v_reuseFailAlloc_958_, 1, v_nextIdx_948_);
v___x_955_ = v_reuseFailAlloc_958_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
lean_object* v___x_956_; uint8_t v_tag_957_; 
v___x_956_ = lean_st_ref_put(v_a_944_, v___x_955_);
v_tag_957_ = 0;
struct lean_results_1 _res = {v___x_952_, v_tag_957_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___redArg___boxed(lean_object* v_pu_960_, lean_object* v_decl_961_, lean_object* v_a_962_, lean_object* v_a_963_){
_start:
{
uint8_t v_pu_boxed_964_; lean_object* v_res_965_; 
v_pu_boxed_964_ = lean_unbox(v_pu_960_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_boxed_964_, v_decl_961_, v_a_962_);
v_res_965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_965_, 0, _res.v0);
}
lean_dec(v_a_962_);
lean_dec_ref(v_decl_961_);
return v_res_965_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseLetDecl(uint8_t v_pu_966_, lean_object* v_decl_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_){
_start:
{
return l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_966_, v_decl_967_, v_a_969_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___boxed(lean_object* v_pu_975_, lean_object* v_decl_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_){
_start:
{
uint8_t v_pu_boxed_982_; lean_object* v_res_983_; 
v_pu_boxed_982_ = lean_unbox(v_pu_975_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl(v_pu_boxed_982_, v_decl_976_, v_a_977_, v_a_978_, v_a_979_, v_a_980_);
v_res_983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_983_, 0, _res.v0);
}
lean_dec(v_a_980_);
lean_dec_ref(v_a_979_);
lean_dec(v_a_978_);
lean_dec_ref(v_a_977_);
lean_dec_ref(v_decl_976_);
return v_res_983_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t v_pu_984_, lean_object* v_decl_985_, uint8_t v_recursive_986_, lean_object* v_a_987_){
_start:
{
lean_object* v___x_989_; lean_object* v_lctx_990_; lean_object* v_nextIdx_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1002_; 
v___x_989_ = lean_st_ref_take(v_a_987_);
v_lctx_990_ = lean_ctor_get(v___x_989_, 0);
v_nextIdx_991_ = lean_ctor_get(v___x_989_, 1);
v_isSharedCheck_1002_ = !lean_is_exclusive(v___x_989_);
if (v_isSharedCheck_1002_ == 0)
{
v___x_993_ = v___x_989_;
v_isShared_994_ = v_isSharedCheck_1002_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_nextIdx_991_);
lean_inc(v_lctx_990_);
lean_dec(v___x_989_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1002_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_998_; 
v___x_995_ = lean_box(0);
v___x_996_ = l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(v_pu_984_, v_lctx_990_, v_decl_985_, v_recursive_986_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 0, v___x_996_);
v___x_998_ = v___x_993_;
goto v_reusejp_997_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_996_);
lean_ctor_set(v_reuseFailAlloc_1001_, 1, v_nextIdx_991_);
v___x_998_ = v_reuseFailAlloc_1001_;
goto v_reusejp_997_;
}
v_reusejp_997_:
{
lean_object* v___x_999_; uint8_t v_tag_1000_; 
v___x_999_ = lean_st_ref_put(v_a_987_, v___x_998_);
v_tag_1000_ = 0;
struct lean_results_1 _res = {v___x_995_, v_tag_1000_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___redArg___boxed(lean_object* v_pu_1003_, lean_object* v_decl_1004_, lean_object* v_recursive_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_){
_start:
{
uint8_t v_pu_boxed_1008_; uint8_t v_recursive_boxed_1009_; lean_object* v_res_1010_; 
v_pu_boxed_1008_ = lean_unbox(v_pu_1003_);
v_recursive_boxed_1009_ = lean_unbox(v_recursive_1005_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_boxed_1008_, v_decl_1004_, v_recursive_boxed_1009_, v_a_1006_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v_a_1006_);
lean_dec_ref(v_decl_1004_);
return v_res_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseFunDecl(uint8_t v_pu_1011_, lean_object* v_decl_1012_, uint8_t v_recursive_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_){
_start:
{
return l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_1011_, v_decl_1012_, v_recursive_1013_, v_a_1015_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___boxed(lean_object* v_pu_1021_, lean_object* v_decl_1022_, lean_object* v_recursive_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_){
_start:
{
uint8_t v_pu_boxed_1029_; uint8_t v_recursive_boxed_1030_; lean_object* v_res_1031_; 
v_pu_boxed_1029_ = lean_unbox(v_pu_1021_);
v_recursive_boxed_1030_ = lean_unbox(v_recursive_1023_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseFunDecl(v_pu_boxed_1029_, v_decl_1022_, v_recursive_boxed_1030_, v_a_1024_, v_a_1025_, v_a_1026_, v_a_1027_);
v_res_1031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1031_, 0, _res.v0);
}
lean_dec(v_a_1027_);
lean_dec_ref(v_a_1026_);
lean_dec(v_a_1025_);
lean_dec_ref(v_a_1024_);
lean_dec_ref(v_decl_1022_);
return v_res_1031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t v_pu_1032_, lean_object* v_code_1033_, lean_object* v_a_1034_){
_start:
{
lean_object* v___x_1036_; lean_object* v_lctx_1037_; lean_object* v_nextIdx_1038_; lean_object* v___x_1040_; uint8_t v_isShared_1041_; uint8_t v_isSharedCheck_1049_; 
v___x_1036_ = lean_st_ref_take(v_a_1034_);
v_lctx_1037_ = lean_ctor_get(v___x_1036_, 0);
v_nextIdx_1038_ = lean_ctor_get(v___x_1036_, 1);
v_isSharedCheck_1049_ = !lean_is_exclusive(v___x_1036_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1040_ = v___x_1036_;
v_isShared_1041_ = v_isSharedCheck_1049_;
goto v_resetjp_1039_;
}
else
{
lean_inc(v_nextIdx_1038_);
lean_inc(v_lctx_1037_);
lean_dec(v___x_1036_);
v___x_1040_ = lean_box(0);
v_isShared_1041_ = v_isSharedCheck_1049_;
goto v_resetjp_1039_;
}
v_resetjp_1039_:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1045_; 
v___x_1042_ = lean_box(0);
v___x_1043_ = l_Lean_Compiler_LCNF_LCtx_eraseCode(v_pu_1032_, v_code_1033_, v_lctx_1037_);
if (v_isShared_1041_ == 0)
{
lean_ctor_set(v___x_1040_, 0, v___x_1043_);
v___x_1045_ = v___x_1040_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1043_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v_nextIdx_1038_);
v___x_1045_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
lean_object* v___x_1046_; uint8_t v_tag_1047_; 
v___x_1046_ = lean_st_ref_put(v_a_1034_, v___x_1045_);
v_tag_1047_ = 0;
struct lean_results_1 _res = {v___x_1042_, v_tag_1047_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg___boxed(lean_object* v_pu_1050_, lean_object* v_code_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
uint8_t v_pu_boxed_1054_; lean_object* v_res_1055_; 
v_pu_boxed_1054_ = lean_unbox(v_pu_1050_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v_pu_boxed_1054_, v_code_1051_, v_a_1052_);
v_res_1055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1055_, 0, _res.v0);
}
lean_dec(v_a_1052_);
lean_dec_ref(v_code_1051_);
return v_res_1055_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode(uint8_t v_pu_1056_, lean_object* v_code_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_){
_start:
{
return l_Lean_Compiler_LCNF_eraseCode___redArg(v_pu_1056_, v_code_1057_, v_a_1059_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___boxed(lean_object* v_pu_1065_, lean_object* v_code_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_){
_start:
{
uint8_t v_pu_boxed_1072_; lean_object* v_res_1073_; 
v_pu_boxed_1072_ = lean_unbox(v_pu_1065_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode(v_pu_boxed_1072_, v_code_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_);
v_res_1073_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1073_, 0, _res.v0);
}
lean_dec(v_a_1070_);
lean_dec_ref(v_a_1069_);
lean_dec(v_a_1068_);
lean_dec_ref(v_a_1067_);
lean_dec_ref(v_code_1066_);
return v_res_1073_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t v_pu_1074_, lean_object* v_param_1075_, lean_object* v_a_1076_){
_start:
{
lean_object* v___x_1078_; lean_object* v_lctx_1079_; lean_object* v_nextIdx_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1091_; 
v___x_1078_ = lean_st_ref_take(v_a_1076_);
v_lctx_1079_ = lean_ctor_get(v___x_1078_, 0);
v_nextIdx_1080_ = lean_ctor_get(v___x_1078_, 1);
v_isSharedCheck_1091_ = !lean_is_exclusive(v___x_1078_);
if (v_isSharedCheck_1091_ == 0)
{
v___x_1082_ = v___x_1078_;
v_isShared_1083_ = v_isSharedCheck_1091_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_nextIdx_1080_);
lean_inc(v_lctx_1079_);
lean_dec(v___x_1078_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1091_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1087_; 
v___x_1084_ = lean_box(0);
v___x_1085_ = l_Lean_Compiler_LCNF_LCtx_eraseParam(v_pu_1074_, v_lctx_1079_, v_param_1075_);
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 0, v___x_1085_);
v___x_1087_ = v___x_1082_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v___x_1085_);
lean_ctor_set(v_reuseFailAlloc_1090_, 1, v_nextIdx_1080_);
v___x_1087_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1088_; uint8_t v_tag_1089_; 
v___x_1088_ = lean_st_ref_put(v_a_1076_, v___x_1087_);
v_tag_1089_ = 0;
struct lean_results_1 _res = {v___x_1084_, v_tag_1089_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg___boxed(lean_object* v_pu_1092_, lean_object* v_param_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_){
_start:
{
uint8_t v_pu_boxed_1096_; lean_object* v_res_1097_; 
v_pu_boxed_1096_ = lean_unbox(v_pu_1092_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParam___redArg(v_pu_boxed_1096_, v_param_1093_, v_a_1094_);
v_res_1097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1097_, 0, _res.v0);
}
lean_dec(v_a_1094_);
lean_dec_ref(v_param_1093_);
return v_res_1097_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseParam(uint8_t v_pu_1098_, lean_object* v_param_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_){
_start:
{
return l_Lean_Compiler_LCNF_eraseParam___redArg(v_pu_1098_, v_param_1099_, v_a_1101_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___boxed(lean_object* v_pu_1107_, lean_object* v_param_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_){
_start:
{
uint8_t v_pu_boxed_1114_; lean_object* v_res_1115_; 
v_pu_boxed_1114_ = lean_unbox(v_pu_1107_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParam(v_pu_boxed_1114_, v_param_1108_, v_a_1109_, v_a_1110_, v_a_1111_, v_a_1112_);
v_res_1115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1115_, 0, _res.v0);
}
lean_dec(v_a_1112_);
lean_dec_ref(v_a_1111_);
lean_dec(v_a_1110_);
lean_dec_ref(v_a_1109_);
lean_dec_ref(v_param_1108_);
return v_res_1115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t v_pu_1116_, lean_object* v_params_1117_, lean_object* v_a_1118_){
_start:
{
lean_object* v___x_1120_; lean_object* v_lctx_1121_; lean_object* v_nextIdx_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1133_; 
v___x_1120_ = lean_st_ref_take(v_a_1118_);
v_lctx_1121_ = lean_ctor_get(v___x_1120_, 0);
v_nextIdx_1122_ = lean_ctor_get(v___x_1120_, 1);
v_isSharedCheck_1133_ = !lean_is_exclusive(v___x_1120_);
if (v_isSharedCheck_1133_ == 0)
{
v___x_1124_ = v___x_1120_;
v_isShared_1125_ = v_isSharedCheck_1133_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_nextIdx_1122_);
lean_inc(v_lctx_1121_);
lean_dec(v___x_1120_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1133_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1129_; 
v___x_1126_ = lean_box(0);
v___x_1127_ = l_Lean_Compiler_LCNF_LCtx_eraseParams(v_pu_1116_, v_lctx_1121_, v_params_1117_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 0, v___x_1127_);
v___x_1129_ = v___x_1124_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v___x_1127_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v_nextIdx_1122_);
v___x_1129_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
lean_object* v___x_1130_; uint8_t v_tag_1131_; 
v___x_1130_ = lean_st_ref_put(v_a_1118_, v___x_1129_);
v_tag_1131_ = 0;
struct lean_results_1 _res = {v___x_1126_, v_tag_1131_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___redArg___boxed(lean_object* v_pu_1134_, lean_object* v_params_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
uint8_t v_pu_boxed_1138_; lean_object* v_res_1139_; 
v_pu_boxed_1138_ = lean_unbox(v_pu_1134_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_boxed_1138_, v_params_1135_, v_a_1136_);
v_res_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1139_, 0, _res.v0);
}
lean_dec(v_a_1136_);
lean_dec_ref(v_params_1135_);
return v_res_1139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseParams(uint8_t v_pu_1140_, lean_object* v_params_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_){
_start:
{
return l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_1140_, v_params_1141_, v_a_1143_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___boxed(lean_object* v_pu_1149_, lean_object* v_params_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_){
_start:
{
uint8_t v_pu_boxed_1156_; lean_object* v_res_1157_; 
v_pu_boxed_1156_ = lean_unbox(v_pu_1149_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams(v_pu_boxed_1156_, v_params_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_);
v_res_1157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1157_, 0, _res.v0);
}
lean_dec(v_a_1154_);
lean_dec_ref(v_a_1153_);
lean_dec(v_a_1152_);
lean_dec_ref(v_a_1151_);
lean_dec_ref(v_params_1150_);
return v_res_1157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(uint8_t v_pu_1158_, lean_object* v_decl_1159_, lean_object* v_a_1160_){
_start:
{
switch(lean_ptr_tag(v_decl_1159_))
{
case 0:
{
lean_object* v_decl_1162_; 
v_decl_1162_ = lean_ctor_get(v_decl_1159_, 0);
return l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_1158_, v_decl_1162_, v_a_1160_);
}
case 1:
{
lean_object* v_decl_1165_; uint8_t v___x_1166_; 
v_decl_1165_ = lean_ctor_get(v_decl_1159_, 0);
v___x_1166_ = 1;
return l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_1158_, v_decl_1165_, v___x_1166_, v_a_1160_);
}
case 2:
{
lean_object* v_decl_1169_; uint8_t v___x_1170_; 
v_decl_1169_ = lean_ctor_get(v_decl_1159_, 0);
v___x_1170_ = 1;
return l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_1158_, v_decl_1169_, v___x_1170_, v_a_1160_);
}
case 10:
{
lean_object* v_results_1173_; 
v_results_1173_ = lean_ctor_get(v_decl_1159_, 0);
return l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_1158_, v_results_1173_, v_a_1160_);
}
default: 
{
lean_object* v___x_1176_; uint8_t v_tag_1177_; 
v___x_1176_ = lean_box(0);
v_tag_1177_ = 0;
struct lean_results_1 _res = {v___x_1176_, v_tag_1177_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___redArg___boxed(lean_object* v_pu_1178_, lean_object* v_decl_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_){
_start:
{
uint8_t v_pu_boxed_1182_; lean_object* v_res_1183_; 
v_pu_boxed_1182_ = lean_unbox(v_pu_1178_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v_pu_boxed_1182_, v_decl_1179_, v_a_1180_);
v_res_1183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1183_, 0, _res.v0);
}
lean_dec(v_a_1180_);
lean_dec_ref(v_decl_1179_);
return v_res_1183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCodeDecl(uint8_t v_pu_1184_, lean_object* v_decl_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_){
_start:
{
return l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v_pu_1184_, v_decl_1185_, v_a_1187_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___boxed(lean_object* v_pu_1193_, lean_object* v_decl_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_){
_start:
{
uint8_t v_pu_boxed_1200_; lean_object* v_res_1201_; 
v_pu_boxed_1200_ = lean_unbox(v_pu_1193_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCodeDecl(v_pu_boxed_1200_, v_decl_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_);
v_res_1201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1201_, 0, _res.v0);
}
lean_dec(v_a_1198_);
lean_dec_ref(v_a_1197_);
lean_dec(v_a_1196_);
lean_dec_ref(v_a_1195_);
lean_dec_ref(v_decl_1194_);
return v_res_1201_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(uint8_t v_pu_1202_, lean_object* v_as_1203_, size_t v_i_1204_, size_t v_stop_1205_, lean_object* v_b_1206_, lean_object* v___y_1207_){
_start:
{
uint8_t v___x_1209_; 
v___x_1209_ = lean_usize_dec_eq(v_i_1204_, v_stop_1205_);
if (v___x_1209_ == 0)
{
lean_object* v___x_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; 
v___x_1210_ = lean_array_uget_borrowed(v_as_1203_, v_i_1204_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v_pu_1202_, v___x_1210_, v___y_1207_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
if (v___y_1212_ == 0)
{
size_t v___x_1213_; size_t v___x_1214_; 
v___x_1213_ = ((size_t)1ULL);
v___x_1214_ = lean_usize_add(v_i_1204_, v___x_1213_);
v_i_1204_ = v___x_1214_;
v_b_1206_ = v___y_1211_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1211_, v___y_1212_};
return _res;
}
}
else
{
uint8_t v_tag_1217_; 
v_tag_1217_ = 0;
struct lean_results_1 _res = {v_b_1206_, v_tag_1217_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg___boxed(lean_object* v_pu_1218_, lean_object* v_as_1219_, lean_object* v_i_1220_, lean_object* v_stop_1221_, lean_object* v_b_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_){
_start:
{
uint8_t v_pu_boxed_1225_; size_t v_i_boxed_1226_; size_t v_stop_boxed_1227_; lean_object* v_res_1228_; 
v_pu_boxed_1225_ = lean_unbox(v_pu_1218_);
v_i_boxed_1226_ = lean_unbox_usize(v_i_1220_);
lean_dec(v_i_1220_);
v_stop_boxed_1227_ = lean_unbox_usize(v_stop_1221_);
lean_dec(v_stop_1221_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(v_pu_boxed_1225_, v_as_1219_, v_i_boxed_1226_, v_stop_boxed_1227_, v_b_1222_, v___y_1223_);
v_res_1228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1228_, 0, _res.v0);
}
lean_dec(v___y_1223_);
lean_dec_ref(v_as_1219_);
return v_res_1228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseCodeDecls(uint8_t v_pu_1229_, lean_object* v_decls_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_){
_start:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; uint8_t v___x_1239_; 
v___x_1236_ = lean_unsigned_to_nat(0u);
v___x_1237_ = lean_array_get_size(v_decls_1230_);
v___x_1238_ = lean_box(0);
v___x_1239_ = lean_nat_dec_lt(v___x_1236_, v___x_1237_);
if (v___x_1239_ == 0)
{
uint8_t v_tag_1240_; 
v_tag_1240_ = 0;
struct lean_results_1 _res = {v___x_1238_, v_tag_1240_};
return _res;
}
else
{
size_t v___x_1241_; size_t v___x_1242_; 
v___x_1241_ = ((size_t)0ULL);
v___x_1242_ = lean_usize_of_nat(v___x_1237_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(v_pu_1229_, v_decls_1230_, v___x_1241_, v___x_1242_, v___x_1238_, v_a_1232_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecls___boxed(lean_object* v_pu_1245_, lean_object* v_decls_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_){
_start:
{
uint8_t v_pu_boxed_1252_; lean_object* v_res_1253_; 
v_pu_boxed_1252_ = lean_unbox(v_pu_1245_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCodeDecls(v_pu_boxed_1252_, v_decls_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_);
v_res_1253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1253_, 0, _res.v0);
}
lean_dec(v_a_1250_);
lean_dec_ref(v_a_1249_);
lean_dec(v_a_1248_);
lean_dec_ref(v_a_1247_);
lean_dec_ref(v_decls_1246_);
return v_res_1253_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0(uint8_t v_pu_1254_, lean_object* v_as_1255_, size_t v_i_1256_, size_t v_stop_1257_, lean_object* v_b_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(v_pu_1254_, v_as_1255_, v_i_1256_, v_stop_1257_, v_b_1258_, v___y_1260_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___boxed(lean_object* v_pu_1266_, lean_object* v_as_1267_, lean_object* v_i_1268_, lean_object* v_stop_1269_, lean_object* v_b_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
uint8_t v_pu_boxed_1276_; size_t v_i_boxed_1277_; size_t v_stop_boxed_1278_; lean_object* v_res_1279_; 
v_pu_boxed_1276_ = lean_unbox(v_pu_1266_);
v_i_boxed_1277_ = lean_unbox_usize(v_i_1268_);
lean_dec(v_i_1268_);
v_stop_boxed_1278_ = lean_unbox_usize(v_stop_1269_);
lean_dec(v_stop_1269_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0(v_pu_boxed_1276_, v_as_1267_, v_i_boxed_1277_, v_stop_boxed_1278_, v_b_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_);
v_res_1279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1279_, 0, _res.v0);
}
lean_dec(v___y_1274_);
lean_dec_ref(v___y_1273_);
lean_dec(v___y_1272_);
lean_dec_ref(v___y_1271_);
lean_dec_ref(v_as_1267_);
return v_res_1279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(lean_object* v_f_1280_, lean_object* v_v_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_){
_start:
{
if (lean_ptr_tag(v_v_1281_) == 0)
{
lean_object* v_code_1287_; lean_object* v___x_1288_; 
v_code_1287_ = lean_ctor_get(v_v_1281_, 0);
lean_inc_ref(v_code_1287_);
lean_dec_ref_known(v_v_1281_, 1);
lean_inc(v___y_1285_);
lean_inc_ref(v___y_1284_);
lean_inc(v___y_1283_);
lean_inc_ref(v___y_1282_);
v___x_1288_ = lean_apply_6(v_f_1280_, v_code_1287_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1288_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1288_);
lean_dec_ref(v___x_1288_);
return _res;
}
else
{
lean_object* v___x_1289_; uint8_t v_tag_1290_; 
lean_dec_ref_known(v_v_1281_, 1);
lean_dec_ref(v_f_1280_);
v___x_1289_ = lean_box(0);
v_tag_1290_ = 0;
struct lean_results_1 _res = {v___x_1289_, v_tag_1290_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg___boxed(lean_object* v_f_1291_, lean_object* v_v_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
lean_object* v_res_1298_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(v_f_1291_, v_v_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_);
v_res_1298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1298_, 0, _res.v0);
}
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
return v_res_1298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0(uint8_t v_pu_1299_, lean_object* v_f_1300_, lean_object* v_v_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(v_f_1300_, v_v_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___boxed(lean_object* v_pu_1309_, lean_object* v_f_1310_, lean_object* v_v_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_){
_start:
{
uint8_t v_pu_boxed_1317_; lean_object* v_res_1318_; 
v_pu_boxed_1317_ = lean_unbox(v_pu_1309_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0(v_pu_boxed_1317_, v_f_1310_, v_v_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_);
v_res_1318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1318_, 0, _res.v0);
}
lean_dec(v___y_1315_);
lean_dec_ref(v___y_1314_);
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
return v_res_1318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eraseDecl(uint8_t v_pu_1319_, lean_object* v_decl_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_){
_start:
{
lean_object* v_toSignature_1326_; lean_object* v_value_1327_; lean_object* v_params_1328_; lean_object* v___y_1329_; uint8_t v___y_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v_toSignature_1326_ = lean_ctor_get(v_decl_1320_, 0);
lean_inc_ref(v_toSignature_1326_);
v_value_1327_ = lean_ctor_get(v_decl_1320_, 1);
lean_inc_ref(v_value_1327_);
lean_dec_ref(v_decl_1320_);
v_params_1328_ = lean_ctor_get(v_toSignature_1326_, 3);
lean_inc_ref(v_params_1328_);
lean_dec_ref(v_toSignature_1326_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_1319_, v_params_1328_, v_a_1322_);
v___y_1329_ = _res.v0;
v___y_1330_ = _res.v1;
}
lean_dec_ref(v_params_1328_);
lean_dec(v___y_1329_);
v___x_1331_ = lean_box(v_pu_1319_);
v___x_1332_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_eraseCode___boxed), 7, 1);
lean_closure_set(v___x_1332_, 0, v___x_1331_);
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(v___x_1332_, v_value_1327_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseDecl___boxed(lean_object* v_pu_1335_, lean_object* v_decl_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_){
_start:
{
uint8_t v_pu_boxed_1342_; lean_object* v_res_1343_; 
v_pu_boxed_1342_ = lean_unbox(v_pu_1335_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseDecl(v_pu_boxed_1342_, v_decl_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_);
v_res_1343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1343_, 0, _res.v0);
}
lean_dec(v_a_1340_);
lean_dec_ref(v_a_1339_);
lean_dec(v_a_1338_);
lean_dec_ref(v_a_1337_);
return v_res_1343_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_erase(uint8_t v_pu_1344_, lean_object* v_decl_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_){
_start:
{
return l_Lean_Compiler_LCNF_eraseDecl(v_pu_1344_, v_decl_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_erase___boxed(lean_object* v_pu_1353_, lean_object* v_decl_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_){
_start:
{
uint8_t v_pu_boxed_1360_; lean_object* v_res_1361_; 
v_pu_boxed_1360_ = lean_unbox(v_pu_1353_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_erase(v_pu_boxed_1360_, v_decl_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v_res_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1361_, 0, _res.v0);
}
lean_dec(v_a_1358_);
lean_dec_ref(v_a_1357_);
lean_dec(v_a_1356_);
lean_dec_ref(v_a_1355_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go_spec__1(lean_object* v_msg_1362_){
_start:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1363_ = l_Lean_instInhabitedExpr;
v___x_1364_ = lean_panic_fn_borrowed(v___x_1363_, v_msg_1362_);
return v___x_1364_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1368_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__2));
v___x_1369_ = lean_unsigned_to_nat(20u);
v___x_1370_ = lean_unsigned_to_nat(216u);
v___x_1371_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__1));
v___x_1372_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__0));
v___x_1373_ = l_mkPanicMessageWithDecl(v___x_1372_, v___x_1371_, v___x_1370_, v___x_1369_, v___x_1368_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(uint8_t v_pu_1374_, lean_object* v_s_1375_, uint8_t v_translator_1376_, lean_object* v_e_1377_){
_start:
{
uint8_t v___x_1378_; 
v___x_1378_ = l_Lean_Expr_hasFVar(v_e_1377_);
if (v___x_1378_ == 0)
{
return v_e_1377_;
}
else
{
switch(lean_ptr_tag(v_e_1377_))
{
case 1:
{
lean_object* v_fvarId_1379_; lean_object* v___x_1380_; 
v_fvarId_1379_ = lean_ctor_get(v_e_1377_, 0);
v___x_1380_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_s_1375_, v_fvarId_1379_);
if (!lean_is_scalar(v___x_1380_))
{
lean_object* v_val_1381_; 
lean_dec_ref_known(v_e_1377_, 1);
v_val_1381_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_val_1381_);
lean_dec_ref_known(v___x_1380_, 1);
switch(lean_obj_tag(v_val_1381_))
{
case 0:
{
lean_object* v___x_1382_; 
v___x_1382_ = l_Lean_Compiler_LCNF_erasedExpr;
return v___x_1382_;
}
case 1:
{
if (v_translator_1376_ == 0)
{
lean_object* v_fvarId_1383_; lean_object* v___x_1384_; 
v_fvarId_1383_ = lean_ctor_get(v_val_1381_, 0);
lean_inc(v_fvarId_1383_);
lean_dec_ref_known(v_val_1381_, 1);
v___x_1384_ = l_Lean_Expr_fvar___override(v_fvarId_1383_);
v_e_1377_ = v___x_1384_;
goto _start;
}
else
{
lean_object* v_fvarId_1386_; lean_object* v___x_1387_; 
v_fvarId_1386_ = lean_ctor_get(v_val_1381_, 0);
lean_inc(v_fvarId_1386_);
lean_dec_ref_known(v_val_1381_, 1);
v___x_1387_ = l_Lean_Expr_fvar___override(v_fvarId_1386_);
return v___x_1387_;
}
}
case 2:
{
if (v_translator_1376_ == 0)
{
lean_object* v_expr_1388_; 
v_expr_1388_ = lean_ctor_get(v_val_1381_, 0);
lean_inc_ref(v_expr_1388_);
lean_dec_ref_known(v_val_1381_, 1);
v_e_1377_ = v_expr_1388_;
goto _start;
}
else
{
lean_object* v_expr_1390_; 
v_expr_1390_ = lean_ctor_get(v_val_1381_, 0);
lean_inc_ref(v_expr_1390_);
lean_dec_ref_known(v_val_1381_, 1);
return v_expr_1390_;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_e_1377_;
}
}
case 5:
{
lean_object* v_fn_1391_; lean_object* v_arg_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; size_t v___x_1395_; size_t v___x_1396_; uint8_t v___x_1397_; 
v_fn_1391_ = lean_ctor_get(v_e_1377_, 0);
v_arg_1392_ = lean_ctor_get(v_e_1377_, 1);
lean_inc_ref(v_fn_1391_);
v___x_1393_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(v_pu_1374_, v_s_1375_, v_translator_1376_, v_fn_1391_);
lean_inc_ref(v_arg_1392_);
v___x_1394_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1374_, v_s_1375_, v_translator_1376_, v_arg_1392_);
v___x_1395_ = lean_ptr_addr(v_fn_1391_);
v___x_1396_ = lean_ptr_addr(v___x_1393_);
v___x_1397_ = lean_usize_dec_eq(v___x_1395_, v___x_1396_);
if (v___x_1397_ == 0)
{
lean_object* v___x_1398_; lean_object* v___x_1399_; 
lean_dec_ref_known(v_e_1377_, 2);
v___x_1398_ = l_Lean_Expr_app___override(v___x_1393_, v___x_1394_);
v___x_1399_ = l_Lean_Expr_headBeta(v___x_1398_);
lean_dec_ref(v___x_1398_);
return v___x_1399_;
}
else
{
size_t v___x_1400_; size_t v___x_1401_; uint8_t v___x_1402_; 
v___x_1400_ = lean_ptr_addr(v_arg_1392_);
v___x_1401_ = lean_ptr_addr(v___x_1394_);
v___x_1402_ = lean_usize_dec_eq(v___x_1400_, v___x_1401_);
if (v___x_1402_ == 0)
{
lean_object* v___x_1403_; lean_object* v___x_1404_; 
lean_dec_ref_known(v_e_1377_, 2);
v___x_1403_ = l_Lean_Expr_app___override(v___x_1393_, v___x_1394_);
v___x_1404_ = l_Lean_Expr_headBeta(v___x_1403_);
lean_dec_ref(v___x_1403_);
return v___x_1404_;
}
else
{
lean_object* v___x_1405_; 
lean_dec_ref(v___x_1394_);
lean_dec_ref(v___x_1393_);
v___x_1405_ = l_Lean_Expr_headBeta(v_e_1377_);
lean_dec_ref_known(v_e_1377_, 2);
return v___x_1405_;
}
}
}
case 6:
{
lean_object* v_binderName_1406_; lean_object* v_binderType_1407_; lean_object* v_body_1408_; uint8_t v_binderInfo_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; size_t v___x_1412_; size_t v___x_1413_; uint8_t v___x_1414_; 
v_binderName_1406_ = lean_ctor_get(v_e_1377_, 0);
v_binderType_1407_ = lean_ctor_get(v_e_1377_, 1);
v_body_1408_ = lean_ctor_get(v_e_1377_, 2);
v_binderInfo_1409_ = lean_ctor_get_uint8(v_e_1377_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1407_);
v___x_1410_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1374_, v_s_1375_, v_translator_1376_, v_binderType_1407_);
lean_inc_ref(v_body_1408_);
v___x_1411_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1374_, v_s_1375_, v_translator_1376_, v_body_1408_);
v___x_1412_ = lean_ptr_addr(v_binderType_1407_);
v___x_1413_ = lean_ptr_addr(v___x_1410_);
v___x_1414_ = lean_usize_dec_eq(v___x_1412_, v___x_1413_);
if (v___x_1414_ == 0)
{
lean_object* v___x_1415_; 
lean_inc(v_binderName_1406_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1415_ = l_Lean_Expr_lam___override(v_binderName_1406_, v___x_1410_, v___x_1411_, v_binderInfo_1409_);
return v___x_1415_;
}
else
{
size_t v___x_1416_; size_t v___x_1417_; uint8_t v___x_1418_; 
v___x_1416_ = lean_ptr_addr(v_body_1408_);
v___x_1417_ = lean_ptr_addr(v___x_1411_);
v___x_1418_ = lean_usize_dec_eq(v___x_1416_, v___x_1417_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; 
lean_inc(v_binderName_1406_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1419_ = l_Lean_Expr_lam___override(v_binderName_1406_, v___x_1410_, v___x_1411_, v_binderInfo_1409_);
return v___x_1419_;
}
else
{
uint8_t v___x_1420_; 
v___x_1420_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1409_, v_binderInfo_1409_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; 
lean_inc(v_binderName_1406_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1421_ = l_Lean_Expr_lam___override(v_binderName_1406_, v___x_1410_, v___x_1411_, v_binderInfo_1409_);
return v___x_1421_;
}
else
{
lean_dec_ref(v___x_1411_);
lean_dec_ref(v___x_1410_);
return v_e_1377_;
}
}
}
}
case 7:
{
lean_object* v_binderName_1422_; lean_object* v_binderType_1423_; lean_object* v_body_1424_; uint8_t v_binderInfo_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; size_t v___x_1428_; size_t v___x_1429_; uint8_t v___x_1430_; 
v_binderName_1422_ = lean_ctor_get(v_e_1377_, 0);
v_binderType_1423_ = lean_ctor_get(v_e_1377_, 1);
v_body_1424_ = lean_ctor_get(v_e_1377_, 2);
v_binderInfo_1425_ = lean_ctor_get_uint8(v_e_1377_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1423_);
v___x_1426_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1374_, v_s_1375_, v_translator_1376_, v_binderType_1423_);
lean_inc_ref(v_body_1424_);
v___x_1427_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1374_, v_s_1375_, v_translator_1376_, v_body_1424_);
v___x_1428_ = lean_ptr_addr(v_binderType_1423_);
v___x_1429_ = lean_ptr_addr(v___x_1426_);
v___x_1430_ = lean_usize_dec_eq(v___x_1428_, v___x_1429_);
if (v___x_1430_ == 0)
{
lean_object* v___x_1431_; 
lean_inc(v_binderName_1422_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1431_ = l_Lean_Expr_forallE___override(v_binderName_1422_, v___x_1426_, v___x_1427_, v_binderInfo_1425_);
return v___x_1431_;
}
else
{
size_t v___x_1432_; size_t v___x_1433_; uint8_t v___x_1434_; 
v___x_1432_ = lean_ptr_addr(v_body_1424_);
v___x_1433_ = lean_ptr_addr(v___x_1427_);
v___x_1434_ = lean_usize_dec_eq(v___x_1432_, v___x_1433_);
if (v___x_1434_ == 0)
{
lean_object* v___x_1435_; 
lean_inc(v_binderName_1422_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1435_ = l_Lean_Expr_forallE___override(v_binderName_1422_, v___x_1426_, v___x_1427_, v_binderInfo_1425_);
return v___x_1435_;
}
else
{
uint8_t v___x_1436_; 
v___x_1436_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1425_, v_binderInfo_1425_);
if (v___x_1436_ == 0)
{
lean_object* v___x_1437_; 
lean_inc(v_binderName_1422_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1437_ = l_Lean_Expr_forallE___override(v_binderName_1422_, v___x_1426_, v___x_1427_, v_binderInfo_1425_);
return v___x_1437_;
}
else
{
lean_dec_ref(v___x_1427_);
lean_dec_ref(v___x_1426_);
return v_e_1377_;
}
}
}
}
case 8:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; 
lean_dec_ref_known(v_e_1377_, 4);
v___x_1438_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3, &l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3);
v___x_1439_ = l_panic___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go_spec__1(v___x_1438_);
return v___x_1439_;
}
case 10:
{
lean_object* v_data_1440_; lean_object* v_expr_1441_; lean_object* v___x_1442_; size_t v___x_1443_; size_t v___x_1444_; uint8_t v___x_1445_; 
v_data_1440_ = lean_ctor_get(v_e_1377_, 0);
v_expr_1441_ = lean_ctor_get(v_e_1377_, 1);
lean_inc_ref(v_expr_1441_);
v___x_1442_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1374_, v_s_1375_, v_translator_1376_, v_expr_1441_);
v___x_1443_ = lean_ptr_addr(v_expr_1441_);
v___x_1444_ = lean_ptr_addr(v___x_1442_);
v___x_1445_ = lean_usize_dec_eq(v___x_1443_, v___x_1444_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; 
lean_inc(v_data_1440_);
lean_dec_ref_known(v_e_1377_, 2);
v___x_1446_ = l_Lean_Expr_mdata___override(v_data_1440_, v___x_1442_);
return v___x_1446_;
}
else
{
lean_dec_ref(v___x_1442_);
return v_e_1377_;
}
}
case 11:
{
lean_object* v_typeName_1447_; lean_object* v_idx_1448_; lean_object* v_struct_1449_; lean_object* v___x_1450_; size_t v___x_1451_; size_t v___x_1452_; uint8_t v___x_1453_; 
v_typeName_1447_ = lean_ctor_get(v_e_1377_, 0);
v_idx_1448_ = lean_ctor_get(v_e_1377_, 1);
v_struct_1449_ = lean_ctor_get(v_e_1377_, 2);
lean_inc_ref(v_struct_1449_);
v___x_1450_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1374_, v_s_1375_, v_translator_1376_, v_struct_1449_);
v___x_1451_ = lean_ptr_addr(v_struct_1449_);
v___x_1452_ = lean_ptr_addr(v___x_1450_);
v___x_1453_ = lean_usize_dec_eq(v___x_1451_, v___x_1452_);
if (v___x_1453_ == 0)
{
lean_object* v___x_1454_; 
lean_inc(v_idx_1448_);
lean_inc(v_typeName_1447_);
lean_dec_ref_known(v_e_1377_, 3);
v___x_1454_ = l_Lean_Expr_proj___override(v_typeName_1447_, v_idx_1448_, v___x_1450_);
return v___x_1454_;
}
else
{
lean_dec_ref(v___x_1450_);
return v_e_1377_;
}
}
default: 
{
return v_e_1377_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(uint8_t v_pu_1455_, lean_object* v_s_1456_, uint8_t v_translator_1457_, lean_object* v_e_1458_){
_start:
{
if (lean_ptr_tag(v_e_1458_) == 5)
{
lean_object* v_fn_1459_; lean_object* v_arg_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; size_t v___x_1463_; size_t v___x_1464_; uint8_t v___x_1465_; 
v_fn_1459_ = lean_ctor_get(v_e_1458_, 0);
v_arg_1460_ = lean_ctor_get(v_e_1458_, 1);
lean_inc_ref(v_fn_1459_);
v___x_1461_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(v_pu_1455_, v_s_1456_, v_translator_1457_, v_fn_1459_);
lean_inc_ref(v_arg_1460_);
v___x_1462_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1455_, v_s_1456_, v_translator_1457_, v_arg_1460_);
v___x_1463_ = lean_ptr_addr(v_fn_1459_);
v___x_1464_ = lean_ptr_addr(v___x_1461_);
v___x_1465_ = lean_usize_dec_eq(v___x_1463_, v___x_1464_);
if (v___x_1465_ == 0)
{
lean_object* v___x_1466_; 
lean_dec_ref_known(v_e_1458_, 2);
v___x_1466_ = l_Lean_Expr_app___override(v___x_1461_, v___x_1462_);
return v___x_1466_;
}
else
{
size_t v___x_1467_; size_t v___x_1468_; uint8_t v___x_1469_; 
v___x_1467_ = lean_ptr_addr(v_arg_1460_);
v___x_1468_ = lean_ptr_addr(v___x_1462_);
v___x_1469_ = lean_usize_dec_eq(v___x_1467_, v___x_1468_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; 
lean_dec_ref_known(v_e_1458_, 2);
v___x_1470_ = l_Lean_Expr_app___override(v___x_1461_, v___x_1462_);
return v___x_1470_;
}
else
{
lean_dec_ref(v___x_1462_);
lean_dec_ref(v___x_1461_);
return v_e_1458_;
}
}
}
else
{
lean_object* v___x_1471_; 
v___x_1471_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1455_, v_s_1456_, v_translator_1457_, v_e_1458_);
return v___x_1471_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp___boxed(lean_object* v_pu_1472_, lean_object* v_s_1473_, lean_object* v_translator_1474_, lean_object* v_e_1475_){
_start:
{
uint8_t v_pu_boxed_1476_; uint8_t v_translator_boxed_1477_; lean_object* v_res_1478_; 
v_pu_boxed_1476_ = lean_unbox(v_pu_1472_);
v_translator_boxed_1477_ = lean_unbox(v_translator_1474_);
v_res_1478_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(v_pu_boxed_1476_, v_s_1473_, v_translator_boxed_1477_, v_e_1475_);
lean_dec_ref(v_s_1473_);
return v_res_1478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___boxed(lean_object* v_pu_1479_, lean_object* v_s_1480_, lean_object* v_translator_1481_, lean_object* v_e_1482_){
_start:
{
uint8_t v_pu_boxed_1483_; uint8_t v_translator_boxed_1484_; lean_object* v_res_1485_; 
v_pu_boxed_1483_ = lean_unbox(v_pu_1479_);
v_translator_boxed_1484_ = lean_unbox(v_translator_1481_);
v_res_1485_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_boxed_1483_, v_s_1480_, v_translator_boxed_1484_, v_e_1482_);
lean_dec_ref(v_s_1480_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp(uint8_t v_pu_1486_, lean_object* v_s_1487_, lean_object* v_e_1488_, uint8_t v_translator_1489_){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1486_, v_s_1487_, v_translator_1489_, v_e_1488_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp___boxed(lean_object* v_pu_1491_, lean_object* v_s_1492_, lean_object* v_e_1493_, lean_object* v_translator_1494_){
_start:
{
uint8_t v_pu_boxed_1495_; uint8_t v_translator_boxed_1496_; lean_object* v_res_1497_; 
v_pu_boxed_1495_ = lean_unbox(v_pu_1491_);
v_translator_boxed_1496_ = lean_unbox(v_translator_1494_);
v_res_1497_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp(v_pu_boxed_1495_, v_s_1492_, v_e_1493_, v_translator_boxed_1496_);
lean_dec_ref(v_s_1492_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl(lean_object* v_x_1498_){
_start:
{
lean_object* v___x_1499_; 
v___x_1499_ = lean_obj_tag_nat(v_x_1498_);
return v___x_1499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl___boxed(lean_object* v_x_1500_){
_start:
{
lean_object* v_res_1501_; 
v_res_1501_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl(v_x_1500_);
lean_dec(v_x_1500_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(lean_object* v_t_1502_, lean_object* v_k_1503_){
_start:
{
if (!lean_is_scalar(v_t_1502_))
{
lean_object* v_fvarId_1504_; lean_object* v___x_1505_; 
v_fvarId_1504_ = lean_ctor_get(v_t_1502_, 0);
lean_inc(v_fvarId_1504_);
lean_dec_ref_known(v_t_1502_, 1);
v___x_1505_ = lean_apply_1(v_k_1503_, v_fvarId_1504_);
return v___x_1505_;
}
else
{
return v_k_1503_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim(lean_object* v_motive_1506_, lean_object* v_ctorIdx_1507_, lean_object* v_t_1508_, lean_object* v_h_1509_, lean_object* v_k_1510_){
_start:
{
lean_object* v___x_1511_; 
v___x_1511_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1508_, v_k_1510_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___boxed(lean_object* v_motive_1512_, lean_object* v_ctorIdx_1513_, lean_object* v_t_1514_, lean_object* v_h_1515_, lean_object* v_k_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim(v_motive_1512_, v_ctorIdx_1513_, v_t_1514_, v_h_1515_, v_k_1516_);
lean_dec(v_ctorIdx_1513_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_fvar_elim___redArg(lean_object* v_t_1518_, lean_object* v_fvar_1519_){
_start:
{
lean_object* v___x_1520_; 
v___x_1520_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1518_, v_fvar_1519_);
return v___x_1520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_fvar_elim(lean_object* v_motive_1521_, lean_object* v_t_1522_, lean_object* v_h_1523_, lean_object* v_fvar_1524_){
_start:
{
lean_object* v___x_1525_; 
v___x_1525_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1522_, v_fvar_1524_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_erased_elim___redArg(lean_object* v_t_1526_, lean_object* v_erased_1527_){
_start:
{
lean_object* v___x_1528_; 
v___x_1528_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1526_, v_erased_1527_);
return v___x_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_erased_elim(lean_object* v_motive_1529_, lean_object* v_t_1530_, lean_object* v_h_1531_, lean_object* v_erased_1532_){
_start:
{
lean_object* v___x_1533_; 
v___x_1533_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1530_, v_erased_1532_);
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg(lean_object* v_s_1538_, lean_object* v_fvarId_1539_, uint8_t v_translator_1540_){
_start:
{
lean_object* v___x_1541_; 
v___x_1541_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_s_1538_, v_fvarId_1539_);
if (!lean_is_scalar(v___x_1541_))
{
lean_object* v_val_1543_; 
lean_dec(v_fvarId_1539_);
v_val_1543_ = lean_ctor_get(v___x_1541_, 0);
lean_inc(v_val_1543_);
lean_dec_ref_known(v___x_1541_, 1);
if (lean_obj_tag(v_val_1543_) == 1)
{
if (v_translator_1540_ == 0)
{
lean_object* v_fvarId_1544_; 
v_fvarId_1544_ = lean_ctor_get(v_val_1543_, 0);
lean_inc(v_fvarId_1544_);
lean_dec_ref_known(v_val_1543_, 1);
v_fvarId_1539_ = v_fvarId_1544_;
goto _start;
}
else
{
lean_object* v_fvarId_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1553_; 
v_fvarId_1546_ = lean_ctor_get(v_val_1543_, 0);
v_isSharedCheck_1553_ = !lean_is_exclusive(v_val_1543_);
if (v_isSharedCheck_1553_ == 0)
{
v___x_1548_ = v_val_1543_;
v_isShared_1549_ = v_isSharedCheck_1553_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_fvarId_1546_);
lean_dec(v_val_1543_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1553_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___x_1551_; 
if (v_isShared_1549_ == 0)
{
lean_ctor_set_tag(v___x_1548_, 0);
v___x_1551_ = v___x_1548_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_fvarId_1546_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
}
}
else
{
lean_object* v___x_1554_; 
lean_dec(v_val_1543_);
v___x_1554_ = lean_box(1);
return v___x_1554_;
}
}
else
{
lean_object* v___x_1542_; 
v___x_1542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1542_, 0, v_fvarId_1539_);
return v___x_1542_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg___boxed(lean_object* v_s_1555_, lean_object* v_fvarId_1556_, lean_object* v_translator_1557_){
_start:
{
uint8_t v_translator_boxed_1558_; lean_object* v_res_1559_; 
v_translator_boxed_1558_ = lean_unbox(v_translator_1557_);
v_res_1559_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1555_, v_fvarId_1556_, v_translator_boxed_1558_);
lean_dec_ref(v_s_1555_);
return v_res_1559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp(uint8_t v_pu_1560_, lean_object* v_s_1561_, lean_object* v_fvarId_1562_, uint8_t v_translator_1563_){
_start:
{
lean_object* v___x_1564_; 
v___x_1564_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1561_, v_fvarId_1562_, v_translator_1563_);
return v___x_1564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___boxed(lean_object* v_pu_1565_, lean_object* v_s_1566_, lean_object* v_fvarId_1567_, lean_object* v_translator_1568_){
_start:
{
uint8_t v_pu_boxed_1569_; uint8_t v_translator_boxed_1570_; lean_object* v_res_1571_; 
v_pu_boxed_1569_ = lean_unbox(v_pu_1565_);
v_translator_boxed_1570_ = lean_unbox(v_translator_1568_);
v_res_1571_ = l_Lean_Compiler_LCNF_normFVarImp(v_pu_boxed_1569_, v_s_1566_, v_fvarId_1567_, v_translator_boxed_1570_);
lean_dec_ref(v_s_1566_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(uint8_t v_pu_1572_, lean_object* v_s_1573_, lean_object* v_arg_1574_, uint8_t v_translator_1575_){
_start:
{
switch(lean_obj_tag(v_arg_1574_))
{
case 0:
{
return v_arg_1574_;
}
case 1:
{
lean_object* v_fvarId_1576_; lean_object* v___x_1577_; 
v_fvarId_1576_ = lean_ctor_get(v_arg_1574_, 0);
v___x_1577_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_s_1573_, v_fvarId_1576_);
if (!lean_is_scalar(v___x_1577_))
{
lean_object* v_val_1578_; 
lean_dec_ref_known(v_arg_1574_, 1);
v_val_1578_ = lean_ctor_get(v___x_1577_, 0);
lean_inc(v_val_1578_);
lean_dec_ref_known(v___x_1577_, 1);
switch(lean_obj_tag(v_val_1578_))
{
case 0:
{
lean_object* v___x_1579_; 
v___x_1579_ = lean_box(0);
return v___x_1579_;
}
case 1:
{
lean_object* v_fvarId_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1588_; 
v_fvarId_1580_ = lean_ctor_get(v_val_1578_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v_val_1578_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1582_ = v_val_1578_;
v_isShared_1583_ = v_isSharedCheck_1588_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_fvarId_1580_);
lean_dec(v_val_1578_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1588_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1585_; 
if (v_isShared_1583_ == 0)
{
v___x_1585_ = v___x_1582_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_fvarId_1580_);
v___x_1585_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
if (v_translator_1575_ == 0)
{
v_arg_1574_ = v___x_1585_;
goto _start;
}
else
{
return v___x_1585_;
}
}
}
}
case 2:
{
lean_object* v_expr_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1596_; 
v_expr_1589_ = lean_ctor_get(v_val_1578_, 0);
v_isSharedCheck_1596_ = !lean_is_exclusive(v_val_1578_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1591_ = v_val_1578_;
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_expr_1589_);
lean_dec(v_val_1578_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1594_; 
if (v_isShared_1592_ == 0)
{
v___x_1594_ = v___x_1591_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_expr_1589_);
v___x_1594_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
return v___x_1594_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_arg_1574_;
}
}
case 2:
{
lean_object* v_expr_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v_expr_1597_ = lean_ctor_get(v_arg_1574_, 0);
lean_inc_ref(v_expr_1597_);
v___x_1598_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1572_, v_s_1573_, v_translator_1575_, v_expr_1597_);
v___x_1599_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateTypeImp(v_pu_1572_, v_arg_1574_, v___x_1598_);
return v___x_1599_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp___boxed(lean_object* v_pu_1600_, lean_object* v_s_1601_, lean_object* v_arg_1602_, lean_object* v_translator_1603_){
_start:
{
uint8_t v_pu_boxed_1604_; uint8_t v_translator_boxed_1605_; lean_object* v_res_1606_; 
v_pu_boxed_1604_ = lean_unbox(v_pu_1600_);
v_translator_boxed_1605_ = lean_unbox(v_translator_1603_);
v_res_1606_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_boxed_1604_, v_s_1601_, v_arg_1602_, v_translator_boxed_1605_);
lean_dec_ref(v_s_1601_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(uint8_t v_pu_1607_, lean_object* v_s_1608_, uint8_t v_translator_1609_, lean_object* v_i_1610_, lean_object* v_as_1611_){
_start:
{
lean_object* v___x_1612_; uint8_t v___x_1613_; 
v___x_1612_ = lean_array_get_size(v_as_1611_);
v___x_1613_ = lean_nat_dec_lt(v_i_1610_, v___x_1612_);
if (v___x_1613_ == 0)
{
lean_dec(v_i_1610_);
return v_as_1611_;
}
else
{
lean_object* v_a_1614_; lean_object* v___x_1615_; size_t v___x_1616_; size_t v___x_1617_; uint8_t v___x_1618_; 
v_a_1614_ = lean_array_fget_borrowed(v_as_1611_, v_i_1610_);
lean_inc(v_a_1614_);
v___x_1615_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_1607_, v_s_1608_, v_a_1614_, v_translator_1609_);
v___x_1616_ = lean_ptr_addr(v_a_1614_);
v___x_1617_ = lean_ptr_addr(v___x_1615_);
v___x_1618_ = lean_usize_dec_eq(v___x_1616_, v___x_1617_);
if (v___x_1618_ == 0)
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1619_ = lean_unsigned_to_nat(1u);
v___x_1620_ = lean_nat_add(v_i_1610_, v___x_1619_);
v___x_1621_ = lean_array_fset(v_as_1611_, v_i_1610_, v___x_1615_);
lean_dec(v_i_1610_);
v_i_1610_ = v___x_1620_;
v_as_1611_ = v___x_1621_;
goto _start;
}
else
{
lean_object* v___x_1623_; lean_object* v___x_1624_; 
lean_dec(v___x_1615_);
v___x_1623_ = lean_unsigned_to_nat(1u);
v___x_1624_ = lean_nat_add(v_i_1610_, v___x_1623_);
lean_dec(v_i_1610_);
v_i_1610_ = v___x_1624_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0___boxed(lean_object* v_pu_1626_, lean_object* v_s_1627_, lean_object* v_translator_1628_, lean_object* v_i_1629_, lean_object* v_as_1630_){
_start:
{
uint8_t v_pu_boxed_1631_; uint8_t v_translator_boxed_1632_; lean_object* v_res_1633_; 
v_pu_boxed_1631_ = lean_unbox(v_pu_1626_);
v_translator_boxed_1632_ = lean_unbox(v_translator_1628_);
v_res_1633_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(v_pu_boxed_1631_, v_s_1627_, v_translator_boxed_1632_, v_i_1629_, v_as_1630_);
lean_dec_ref(v_s_1627_);
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(uint8_t v_pu_1634_, lean_object* v_s_1635_, lean_object* v_args_1636_, uint8_t v_translator_1637_){
_start:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; 
v___x_1638_ = lean_unsigned_to_nat(0u);
v___x_1639_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(v_pu_1634_, v_s_1635_, v_translator_1637_, v___x_1638_, v_args_1636_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp___boxed(lean_object* v_pu_1640_, lean_object* v_s_1641_, lean_object* v_args_1642_, lean_object* v_translator_1643_){
_start:
{
uint8_t v_pu_boxed_1644_; uint8_t v_translator_boxed_1645_; lean_object* v_res_1646_; 
v_pu_boxed_1644_ = lean_unbox(v_pu_1640_);
v_translator_boxed_1645_ = lean_unbox(v_translator_1643_);
v_res_1646_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_boxed_1644_, v_s_1641_, v_args_1642_, v_translator_boxed_1645_);
lean_dec_ref(v_s_1641_);
return v_res_1646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(uint8_t v_pu_1647_, lean_object* v_s_1648_, lean_object* v_e_1649_, uint8_t v_translator_1650_){
_start:
{
lean_object* v_fvarId_1652_; lean_object* v_args_1658_; 
switch(lean_obj_tag(v_e_1649_))
{
case 2:
{
lean_object* v_struct_1661_; lean_object* v___x_1662_; 
v_struct_1661_ = lean_ctor_get(v_e_1649_, 2);
lean_inc(v_struct_1661_);
v___x_1662_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1648_, v_struct_1661_, v_translator_1650_);
if (!lean_is_scalar(v___x_1662_))
{
lean_object* v_fvarId_1663_; lean_object* v___x_1664_; 
v_fvarId_1663_ = lean_ctor_get(v___x_1662_, 0);
lean_inc(v_fvarId_1663_);
lean_dec_ref_known(v___x_1662_, 1);
v___x_1664_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1647_, v_e_1649_, v_fvarId_1663_);
return v___x_1664_;
}
else
{
lean_object* v___x_1665_; 
lean_dec_ref_known(v_e_1649_, 3);
v___x_1665_ = lean_box(1);
return v___x_1665_;
}
}
case 3:
{
lean_object* v_args_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
v_args_1666_ = lean_ctor_get(v_e_1649_, 2);
lean_inc_ref(v_args_1666_);
v___x_1667_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1647_, v_s_1648_, v_args_1666_, v_translator_1650_);
v___x_1668_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1649_, v___x_1667_);
return v___x_1668_;
}
case 4:
{
lean_object* v_fvarId_1669_; lean_object* v_args_1670_; lean_object* v___x_1671_; 
v_fvarId_1669_ = lean_ctor_get(v_e_1649_, 0);
v_args_1670_ = lean_ctor_get(v_e_1649_, 1);
lean_inc(v_fvarId_1669_);
v___x_1671_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1648_, v_fvarId_1669_, v_translator_1650_);
if (!lean_is_scalar(v___x_1671_))
{
lean_object* v_fvarId_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v_fvarId_1672_ = lean_ctor_get(v___x_1671_, 0);
lean_inc(v_fvarId_1672_);
lean_dec_ref_known(v___x_1671_, 1);
lean_inc_ref(v_args_1670_);
v___x_1673_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1647_, v_s_1648_, v_args_1670_, v_translator_1650_);
v___x_1674_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateFVarImp___redArg(v_e_1649_, v_fvarId_1672_, v___x_1673_);
return v___x_1674_;
}
else
{
lean_object* v___x_1675_; 
lean_dec_ref_known(v_e_1649_, 2);
v___x_1675_ = lean_box(1);
return v___x_1675_;
}
}
case 5:
{
lean_object* v_args_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
v_args_1676_ = lean_ctor_get(v_e_1649_, 1);
lean_inc_ref(v_args_1676_);
v___x_1677_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1647_, v_s_1648_, v_args_1676_, v_translator_1650_);
v___x_1678_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1649_, v___x_1677_);
return v___x_1678_;
}
case 6:
{
lean_object* v_var_1679_; 
v_var_1679_ = lean_ctor_get(v_e_1649_, 1);
lean_inc(v_var_1679_);
v_fvarId_1652_ = v_var_1679_;
goto v___jp_1651_;
}
case 7:
{
lean_object* v_var_1680_; 
v_var_1680_ = lean_ctor_get(v_e_1649_, 1);
lean_inc(v_var_1680_);
v_fvarId_1652_ = v_var_1680_;
goto v___jp_1651_;
}
case 8:
{
lean_object* v_var_1681_; lean_object* v___x_1682_; 
v_var_1681_ = lean_ctor_get(v_e_1649_, 2);
lean_inc(v_var_1681_);
v___x_1682_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1648_, v_var_1681_, v_translator_1650_);
if (!lean_is_scalar(v___x_1682_))
{
lean_object* v_fvarId_1683_; lean_object* v___x_1684_; 
v_fvarId_1683_ = lean_ctor_get(v___x_1682_, 0);
lean_inc(v_fvarId_1683_);
lean_dec_ref_known(v___x_1682_, 1);
v___x_1684_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1647_, v_e_1649_, v_fvarId_1683_);
return v___x_1684_;
}
else
{
lean_object* v___x_1685_; 
lean_dec_ref_known(v_e_1649_, 3);
v___x_1685_ = lean_box(1);
return v___x_1685_;
}
}
case 9:
{
lean_object* v_args_1686_; 
v_args_1686_ = lean_ctor_get(v_e_1649_, 1);
lean_inc_ref(v_args_1686_);
v_args_1658_ = v_args_1686_;
goto v___jp_1657_;
}
case 10:
{
lean_object* v_args_1687_; 
v_args_1687_ = lean_ctor_get(v_e_1649_, 1);
lean_inc_ref(v_args_1687_);
v_args_1658_ = v_args_1687_;
goto v___jp_1657_;
}
case 11:
{
lean_object* v_n_1688_; lean_object* v_var_1689_; lean_object* v___x_1690_; 
v_n_1688_ = lean_ctor_get(v_e_1649_, 0);
lean_inc(v_n_1688_);
v_var_1689_ = lean_ctor_get(v_e_1649_, 1);
lean_inc(v_var_1689_);
v___x_1690_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1648_, v_var_1689_, v_translator_1650_);
if (!lean_is_scalar(v___x_1690_))
{
lean_object* v_fvarId_1691_; lean_object* v___x_1692_; 
v_fvarId_1691_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_fvarId_1691_);
lean_dec_ref_known(v___x_1690_, 1);
v___x_1692_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateResetImp___redArg(v_e_1649_, v_n_1688_, v_fvarId_1691_);
return v___x_1692_;
}
else
{
lean_object* v___x_1693_; 
lean_dec_ref_known(v_e_1649_, 2);
lean_dec(v_n_1688_);
v___x_1693_ = lean_box(1);
return v___x_1693_;
}
}
case 12:
{
lean_object* v_var_1694_; lean_object* v_i_1695_; uint8_t v_updateHeader_1696_; lean_object* v_args_1697_; lean_object* v___x_1698_; 
v_var_1694_ = lean_ctor_get(v_e_1649_, 0);
v_i_1695_ = lean_ctor_get(v_e_1649_, 1);
lean_inc_ref(v_i_1695_);
v_updateHeader_1696_ = lean_ctor_get_uint8(v_e_1649_, sizeof(void*)*3);
v_args_1697_ = lean_ctor_get(v_e_1649_, 2);
lean_inc(v_var_1694_);
v___x_1698_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1648_, v_var_1694_, v_translator_1650_);
if (!lean_is_scalar(v___x_1698_))
{
lean_object* v_fvarId_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; 
v_fvarId_1699_ = lean_ctor_get(v___x_1698_, 0);
lean_inc(v_fvarId_1699_);
lean_dec_ref_known(v___x_1698_, 1);
lean_inc_ref(v_args_1697_);
v___x_1700_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1647_, v_s_1648_, v_args_1697_, v_translator_1650_);
v___x_1701_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateReuseImp___redArg(v_e_1649_, v_fvarId_1699_, v_i_1695_, v_updateHeader_1696_, v___x_1700_);
return v___x_1701_;
}
else
{
lean_object* v___x_1702_; 
lean_dec_ref(v_i_1695_);
lean_dec_ref_known(v_e_1649_, 3);
v___x_1702_ = lean_box(1);
return v___x_1702_;
}
}
case 13:
{
lean_object* v_ty_1703_; lean_object* v_fvarId_1704_; lean_object* v___x_1705_; 
v_ty_1703_ = lean_ctor_get(v_e_1649_, 0);
lean_inc_ref(v_ty_1703_);
v_fvarId_1704_ = lean_ctor_get(v_e_1649_, 1);
lean_inc(v_fvarId_1704_);
v___x_1705_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1648_, v_fvarId_1704_, v_translator_1650_);
if (!lean_is_scalar(v___x_1705_))
{
lean_object* v_fvarId_1706_; lean_object* v___x_1707_; 
v_fvarId_1706_ = lean_ctor_get(v___x_1705_, 0);
lean_inc(v_fvarId_1706_);
lean_dec_ref_known(v___x_1705_, 1);
v___x_1707_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateBoxImp___redArg(v_e_1649_, v_ty_1703_, v_fvarId_1706_);
return v___x_1707_;
}
else
{
lean_object* v___x_1708_; 
lean_dec_ref(v_ty_1703_);
lean_dec_ref_known(v_e_1649_, 2);
v___x_1708_ = lean_box(1);
return v___x_1708_;
}
}
case 14:
{
lean_object* v_fvarId_1709_; lean_object* v___x_1710_; 
v_fvarId_1709_ = lean_ctor_get(v_e_1649_, 0);
lean_inc(v_fvarId_1709_);
v___x_1710_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1648_, v_fvarId_1709_, v_translator_1650_);
if (!lean_is_scalar(v___x_1710_))
{
lean_object* v_fvarId_1711_; lean_object* v___x_1712_; 
v_fvarId_1711_ = lean_ctor_get(v___x_1710_, 0);
lean_inc(v_fvarId_1711_);
lean_dec_ref_known(v___x_1710_, 1);
v___x_1712_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateUnboxImp___redArg(v_e_1649_, v_fvarId_1711_);
return v___x_1712_;
}
else
{
lean_object* v___x_1713_; 
lean_dec_ref_known(v_e_1649_, 1);
v___x_1713_ = lean_box(1);
return v___x_1713_;
}
}
case 15:
{
lean_object* v_fvarId_1714_; lean_object* v___x_1715_; 
v_fvarId_1714_ = lean_ctor_get(v_e_1649_, 0);
lean_inc(v_fvarId_1714_);
v___x_1715_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1648_, v_fvarId_1714_, v_translator_1650_);
if (!lean_is_scalar(v___x_1715_))
{
lean_object* v_fvarId_1716_; lean_object* v___x_1717_; 
v_fvarId_1716_ = lean_ctor_get(v___x_1715_, 0);
lean_inc(v_fvarId_1716_);
lean_dec_ref_known(v___x_1715_, 1);
v___x_1717_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateIsSharedImp___redArg(v_e_1649_, v_fvarId_1716_);
return v___x_1717_;
}
else
{
lean_object* v___x_1718_; 
lean_dec_ref_known(v_e_1649_, 1);
v___x_1718_ = lean_box(1);
return v___x_1718_;
}
}
default: 
{
return v_e_1649_;
}
}
v___jp_1651_:
{
lean_object* v___x_1653_; 
v___x_1653_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1648_, v_fvarId_1652_, v_translator_1650_);
if (!lean_is_scalar(v___x_1653_))
{
lean_object* v_fvarId_1654_; lean_object* v___x_1655_; 
v_fvarId_1654_ = lean_ctor_get(v___x_1653_, 0);
lean_inc(v_fvarId_1654_);
lean_dec_ref_known(v___x_1653_, 1);
v___x_1655_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1647_, v_e_1649_, v_fvarId_1654_);
return v___x_1655_;
}
else
{
lean_object* v___x_1656_; 
lean_dec(v_e_1649_);
v___x_1656_ = lean_box(1);
return v___x_1656_;
}
}
v___jp_1657_:
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1659_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1647_, v_s_1648_, v_args_1658_, v_translator_1650_);
v___x_1660_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1649_, v___x_1659_);
return v___x_1660_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp___boxed(lean_object* v_pu_1719_, lean_object* v_s_1720_, lean_object* v_e_1721_, lean_object* v_translator_1722_){
_start:
{
uint8_t v_pu_boxed_1723_; uint8_t v_translator_boxed_1724_; lean_object* v_res_1725_; 
v_pu_boxed_1723_ = lean_unbox(v_pu_1719_);
v_translator_boxed_1724_ = lean_unbox(v_translator_1722_);
v_res_1725_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_boxed_1723_, v_s_1720_, v_e_1721_, v_translator_boxed_1724_);
lean_dec_ref(v_s_1720_);
return v_res_1725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift___redArg(lean_object* v_inst_1726_, lean_object* v_inst_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = lean_apply_2(v_inst_1726_, lean_box(0), v_inst_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift(uint8_t v_pu_1729_, uint8_t v_t_1730_, lean_object* v_m_1731_, lean_object* v_n_1732_, lean_object* v_inst_1733_, lean_object* v_inst_1734_){
_start:
{
lean_object* v___x_1735_; 
v___x_1735_ = lean_apply_2(v_inst_1733_, lean_box(0), v_inst_1734_);
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift___boxed(lean_object* v_pu_1736_, lean_object* v_t_1737_, lean_object* v_m_1738_, lean_object* v_n_1739_, lean_object* v_inst_1740_, lean_object* v_inst_1741_){
_start:
{
uint8_t v_pu_boxed_1742_; uint8_t v_t_boxed_1743_; lean_object* v_res_1744_; 
v_pu_boxed_1742_ = lean_unbox(v_pu_1736_);
v_t_boxed_1743_ = lean_unbox(v_t_1737_);
v_res_1744_ = l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift(v_pu_boxed_1742_, v_t_boxed_1743_, v_m_1738_, v_n_1739_, v_inst_1740_, v_inst_1741_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0(lean_object* v_inst_1745_, lean_object* v_inst_1746_, lean_object* v_f_1747_){
_start:
{
lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1748_ = lean_apply_1(v_inst_1745_, v_f_1747_);
v___x_1749_ = lean_apply_2(v_inst_1746_, lean_box(0), v___x_1748_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg(lean_object* v_inst_1750_, lean_object* v_inst_1751_){
_start:
{
lean_object* v___f_1752_; 
v___f_1752_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1752_, 0, v_inst_1751_);
lean_closure_set(v___f_1752_, 1, v_inst_1750_);
return v___f_1752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift(uint8_t v_pu_1753_, lean_object* v_m_1754_, lean_object* v_n_1755_, lean_object* v_inst_1756_, lean_object* v_inst_1757_){
_start:
{
lean_object* v___f_1758_; 
v___f_1758_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1758_, 0, v_inst_1757_);
lean_closure_set(v___f_1758_, 1, v_inst_1756_);
return v___f_1758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___boxed(lean_object* v_pu_1759_, lean_object* v_m_1760_, lean_object* v_n_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_){
_start:
{
uint8_t v_pu_boxed_1764_; lean_object* v_res_1765_; 
v_pu_boxed_1764_ = lean_unbox(v_pu_1759_);
v_res_1765_ = l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift(v_pu_boxed_1764_, v_m_1760_, v_n_1761_, v_inst_1762_, v_inst_1763_);
return v_res_1765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___redArg___lam__0(lean_object* v___x_1766_, lean_object* v___x_1767_, lean_object* v_fvarId_1768_, lean_object* v_arg_1769_, lean_object* v_s_1770_){
_start:
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_1766_, v___x_1767_, v_s_1770_, v_fvarId_1768_, v_arg_1769_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___redArg(lean_object* v_inst_1774_, lean_object* v_fvarId_1775_, lean_object* v_arg_1776_){
_start:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___f_1779_; lean_object* v___x_1780_; 
v___x_1777_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1778_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1779_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1779_, 0, v___x_1777_);
lean_closure_set(v___f_1779_, 1, v___x_1778_);
lean_closure_set(v___f_1779_, 2, v_fvarId_1775_);
lean_closure_set(v___f_1779_, 3, v_arg_1776_);
v___x_1780_ = lean_apply_1(v_inst_1774_, v___f_1779_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst(lean_object* v_m_1781_, uint8_t v_pu_1782_, lean_object* v_inst_1783_, lean_object* v_fvarId_1784_, lean_object* v_arg_1785_){
_start:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___f_1788_; lean_object* v___x_1789_; 
v___x_1786_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1787_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1788_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1788_, 0, v___x_1786_);
lean_closure_set(v___f_1788_, 1, v___x_1787_);
lean_closure_set(v___f_1788_, 2, v_fvarId_1784_);
lean_closure_set(v___f_1788_, 3, v_arg_1785_);
v___x_1789_ = lean_apply_1(v_inst_1783_, v___f_1788_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___boxed(lean_object* v_m_1790_, lean_object* v_pu_1791_, lean_object* v_inst_1792_, lean_object* v_fvarId_1793_, lean_object* v_arg_1794_){
_start:
{
uint8_t v_pu_boxed_1795_; lean_object* v_res_1796_; 
v_pu_boxed_1795_ = lean_unbox(v_pu_1791_);
v_res_1796_ = l_Lean_Compiler_LCNF_addSubst(v_m_1790_, v_pu_boxed_1795_, v_inst_1792_, v_fvarId_1793_, v_arg_1794_);
return v_res_1796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0(lean_object* v_fvarId_x27_1797_, lean_object* v___x_1798_, lean_object* v___x_1799_, lean_object* v_fvarId_1800_, lean_object* v_s_1801_){
_start:
{
lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1802_, 0, v_fvarId_x27_1797_);
v___x_1803_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_1798_, v___x_1799_, v_s_1801_, v_fvarId_1800_, v___x_1802_);
return v___x_1803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___redArg(lean_object* v_inst_1804_, lean_object* v_fvarId_1805_, lean_object* v_fvarId_x27_1806_){
_start:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___f_1809_; lean_object* v___x_1810_; 
v___x_1807_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1808_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1809_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1809_, 0, v_fvarId_x27_1806_);
lean_closure_set(v___f_1809_, 1, v___x_1807_);
lean_closure_set(v___f_1809_, 2, v___x_1808_);
lean_closure_set(v___f_1809_, 3, v_fvarId_1805_);
v___x_1810_ = lean_apply_1(v_inst_1804_, v___f_1809_);
return v___x_1810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst(lean_object* v_m_1811_, uint8_t v_ph_1812_, lean_object* v_inst_1813_, lean_object* v_fvarId_1814_, lean_object* v_fvarId_x27_1815_){
_start:
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___f_1818_; lean_object* v___x_1819_; 
v___x_1816_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1817_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1818_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1818_, 0, v_fvarId_x27_1815_);
lean_closure_set(v___f_1818_, 1, v___x_1816_);
lean_closure_set(v___f_1818_, 2, v___x_1817_);
lean_closure_set(v___f_1818_, 3, v_fvarId_1814_);
v___x_1819_ = lean_apply_1(v_inst_1813_, v___f_1818_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___boxed(lean_object* v_m_1820_, lean_object* v_ph_1821_, lean_object* v_inst_1822_, lean_object* v_fvarId_1823_, lean_object* v_fvarId_x27_1824_){
_start:
{
uint8_t v_ph_boxed_1825_; lean_object* v_res_1826_; 
v_ph_boxed_1825_ = lean_unbox(v_ph_1821_);
v_res_1826_ = l_Lean_Compiler_LCNF_addFVarSubst(v_m_1820_, v_ph_boxed_1825_, v_inst_1822_, v_fvarId_1823_, v_fvarId_x27_1824_);
return v_res_1826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___lam__0(lean_object* v_fvarId_1827_, uint8_t v_t_1828_, lean_object* v_toPure_1829_, lean_object* v_____do__lift_1830_){
_start:
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_____do__lift_1830_, v_fvarId_1827_, v_t_1828_);
v___x_1832_ = lean_apply_2(v_toPure_1829_, lean_box(0), v___x_1831_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed(lean_object* v_fvarId_1833_, lean_object* v_t_1834_, lean_object* v_toPure_1835_, lean_object* v_____do__lift_1836_){
_start:
{
uint8_t v_t_boxed_1837_; lean_object* v_res_1838_; 
v_t_boxed_1837_ = lean_unbox(v_t_1834_);
v_res_1838_ = l_Lean_Compiler_LCNF_normFVar___redArg___lam__0(v_fvarId_1833_, v_t_boxed_1837_, v_toPure_1835_, v_____do__lift_1836_);
lean_dec_ref(v_____do__lift_1836_);
return v_res_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg(uint8_t v_t_1839_, lean_object* v_inst_1840_, lean_object* v_inst_1841_, lean_object* v_fvarId_1842_){
_start:
{
lean_object* v_toApplicative_1843_; lean_object* v_toBind_1844_; lean_object* v_toPure_1845_; lean_object* v___x_1846_; lean_object* v___f_1847_; lean_object* v___x_1848_; 
v_toApplicative_1843_ = lean_ctor_get(v_inst_1841_, 0);
lean_inc_ref(v_toApplicative_1843_);
v_toBind_1844_ = lean_ctor_get(v_inst_1841_, 1);
lean_inc(v_toBind_1844_);
lean_dec_ref(v_inst_1841_);
v_toPure_1845_ = lean_ctor_get(v_toApplicative_1843_, 1);
lean_inc(v_toPure_1845_);
lean_dec_ref(v_toApplicative_1843_);
v___x_1846_ = lean_box(v_t_1839_);
v___f_1847_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1847_, 0, v_fvarId_1842_);
lean_closure_set(v___f_1847_, 1, v___x_1846_);
lean_closure_set(v___f_1847_, 2, v_toPure_1845_);
v___x_1848_ = lean_apply_4(v_toBind_1844_, lean_box(0), lean_box(0), v_inst_1840_, v___f_1847_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___boxed(lean_object* v_t_1849_, lean_object* v_inst_1850_, lean_object* v_inst_1851_, lean_object* v_fvarId_1852_){
_start:
{
uint8_t v_t_boxed_1853_; lean_object* v_res_1854_; 
v_t_boxed_1853_ = lean_unbox(v_t_1849_);
v_res_1854_ = l_Lean_Compiler_LCNF_normFVar___redArg(v_t_boxed_1853_, v_inst_1850_, v_inst_1851_, v_fvarId_1852_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar(lean_object* v_m_1855_, uint8_t v_pu_1856_, uint8_t v_t_1857_, lean_object* v_inst_1858_, lean_object* v_inst_1859_, lean_object* v_fvarId_1860_){
_start:
{
lean_object* v_toApplicative_1861_; lean_object* v_toBind_1862_; lean_object* v_toPure_1863_; lean_object* v___x_1864_; lean_object* v___f_1865_; lean_object* v___x_1866_; 
v_toApplicative_1861_ = lean_ctor_get(v_inst_1859_, 0);
lean_inc_ref(v_toApplicative_1861_);
v_toBind_1862_ = lean_ctor_get(v_inst_1859_, 1);
lean_inc(v_toBind_1862_);
lean_dec_ref(v_inst_1859_);
v_toPure_1863_ = lean_ctor_get(v_toApplicative_1861_, 1);
lean_inc(v_toPure_1863_);
lean_dec_ref(v_toApplicative_1861_);
v___x_1864_ = lean_box(v_t_1857_);
v___f_1865_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1865_, 0, v_fvarId_1860_);
lean_closure_set(v___f_1865_, 1, v___x_1864_);
lean_closure_set(v___f_1865_, 2, v_toPure_1863_);
v___x_1866_ = lean_apply_4(v_toBind_1862_, lean_box(0), lean_box(0), v_inst_1858_, v___f_1865_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___boxed(lean_object* v_m_1867_, lean_object* v_pu_1868_, lean_object* v_t_1869_, lean_object* v_inst_1870_, lean_object* v_inst_1871_, lean_object* v_fvarId_1872_){
_start:
{
uint8_t v_pu_boxed_1873_; uint8_t v_t_boxed_1874_; lean_object* v_res_1875_; 
v_pu_boxed_1873_ = lean_unbox(v_pu_1868_);
v_t_boxed_1874_ = lean_unbox(v_t_1869_);
v_res_1875_ = l_Lean_Compiler_LCNF_normFVar(v_m_1867_, v_pu_boxed_1873_, v_t_boxed_1874_, v_inst_1870_, v_inst_1871_, v_fvarId_1872_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___lam__0(uint8_t v_pu_1876_, uint8_t v_t_1877_, lean_object* v_e_1878_, lean_object* v_toPure_1879_, lean_object* v_____do__lift_1880_){
_start:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; 
v___x_1881_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1876_, v_____do__lift_1880_, v_t_1877_, v_e_1878_);
v___x_1882_ = lean_apply_2(v_toPure_1879_, lean_box(0), v___x_1881_);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed(lean_object* v_pu_1883_, lean_object* v_t_1884_, lean_object* v_e_1885_, lean_object* v_toPure_1886_, lean_object* v_____do__lift_1887_){
_start:
{
uint8_t v_pu_boxed_1888_; uint8_t v_t_boxed_1889_; lean_object* v_res_1890_; 
v_pu_boxed_1888_ = lean_unbox(v_pu_1883_);
v_t_boxed_1889_ = lean_unbox(v_t_1884_);
v_res_1890_ = l_Lean_Compiler_LCNF_normExpr___redArg___lam__0(v_pu_boxed_1888_, v_t_boxed_1889_, v_e_1885_, v_toPure_1886_, v_____do__lift_1887_);
lean_dec_ref(v_____do__lift_1887_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg(uint8_t v_pu_1891_, uint8_t v_t_1892_, lean_object* v_inst_1893_, lean_object* v_inst_1894_, lean_object* v_e_1895_){
_start:
{
lean_object* v_toApplicative_1896_; lean_object* v_toBind_1897_; lean_object* v_toPure_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___f_1901_; lean_object* v___x_1902_; 
v_toApplicative_1896_ = lean_ctor_get(v_inst_1894_, 0);
lean_inc_ref(v_toApplicative_1896_);
v_toBind_1897_ = lean_ctor_get(v_inst_1894_, 1);
lean_inc(v_toBind_1897_);
lean_dec_ref(v_inst_1894_);
v_toPure_1898_ = lean_ctor_get(v_toApplicative_1896_, 1);
lean_inc(v_toPure_1898_);
lean_dec_ref(v_toApplicative_1896_);
v___x_1899_ = lean_box(v_pu_1891_);
v___x_1900_ = lean_box(v_t_1892_);
v___f_1901_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1901_, 0, v___x_1899_);
lean_closure_set(v___f_1901_, 1, v___x_1900_);
lean_closure_set(v___f_1901_, 2, v_e_1895_);
lean_closure_set(v___f_1901_, 3, v_toPure_1898_);
v___x_1902_ = lean_apply_4(v_toBind_1897_, lean_box(0), lean_box(0), v_inst_1893_, v___f_1901_);
return v___x_1902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___boxed(lean_object* v_pu_1903_, lean_object* v_t_1904_, lean_object* v_inst_1905_, lean_object* v_inst_1906_, lean_object* v_e_1907_){
_start:
{
uint8_t v_pu_boxed_1908_; uint8_t v_t_boxed_1909_; lean_object* v_res_1910_; 
v_pu_boxed_1908_ = lean_unbox(v_pu_1903_);
v_t_boxed_1909_ = lean_unbox(v_t_1904_);
v_res_1910_ = l_Lean_Compiler_LCNF_normExpr___redArg(v_pu_boxed_1908_, v_t_boxed_1909_, v_inst_1905_, v_inst_1906_, v_e_1907_);
return v_res_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr(lean_object* v_m_1911_, uint8_t v_pu_1912_, uint8_t v_t_1913_, lean_object* v_inst_1914_, lean_object* v_inst_1915_, lean_object* v_e_1916_){
_start:
{
lean_object* v_toApplicative_1917_; lean_object* v_toBind_1918_; lean_object* v_toPure_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___f_1922_; lean_object* v___x_1923_; 
v_toApplicative_1917_ = lean_ctor_get(v_inst_1915_, 0);
lean_inc_ref(v_toApplicative_1917_);
v_toBind_1918_ = lean_ctor_get(v_inst_1915_, 1);
lean_inc(v_toBind_1918_);
lean_dec_ref(v_inst_1915_);
v_toPure_1919_ = lean_ctor_get(v_toApplicative_1917_, 1);
lean_inc(v_toPure_1919_);
lean_dec_ref(v_toApplicative_1917_);
v___x_1920_ = lean_box(v_pu_1912_);
v___x_1921_ = lean_box(v_t_1913_);
v___f_1922_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1922_, 0, v___x_1920_);
lean_closure_set(v___f_1922_, 1, v___x_1921_);
lean_closure_set(v___f_1922_, 2, v_e_1916_);
lean_closure_set(v___f_1922_, 3, v_toPure_1919_);
v___x_1923_ = lean_apply_4(v_toBind_1918_, lean_box(0), lean_box(0), v_inst_1914_, v___f_1922_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___boxed(lean_object* v_m_1924_, lean_object* v_pu_1925_, lean_object* v_t_1926_, lean_object* v_inst_1927_, lean_object* v_inst_1928_, lean_object* v_e_1929_){
_start:
{
uint8_t v_pu_boxed_1930_; uint8_t v_t_boxed_1931_; lean_object* v_res_1932_; 
v_pu_boxed_1930_ = lean_unbox(v_pu_1925_);
v_t_boxed_1931_ = lean_unbox(v_t_1926_);
v_res_1932_ = l_Lean_Compiler_LCNF_normExpr(v_m_1924_, v_pu_boxed_1930_, v_t_boxed_1931_, v_inst_1927_, v_inst_1928_, v_e_1929_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___lam__0(uint8_t v_pu_1933_, lean_object* v_arg_1934_, uint8_t v_t_1935_, lean_object* v_toPure_1936_, lean_object* v_____do__lift_1937_){
_start:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; 
v___x_1938_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_1933_, v_____do__lift_1937_, v_arg_1934_, v_t_1935_);
v___x_1939_ = lean_apply_2(v_toPure_1936_, lean_box(0), v___x_1938_);
return v___x_1939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed(lean_object* v_pu_1940_, lean_object* v_arg_1941_, lean_object* v_t_1942_, lean_object* v_toPure_1943_, lean_object* v_____do__lift_1944_){
_start:
{
uint8_t v_pu_boxed_1945_; uint8_t v_t_boxed_1946_; lean_object* v_res_1947_; 
v_pu_boxed_1945_ = lean_unbox(v_pu_1940_);
v_t_boxed_1946_ = lean_unbox(v_t_1942_);
v_res_1947_ = l_Lean_Compiler_LCNF_normArg___redArg___lam__0(v_pu_boxed_1945_, v_arg_1941_, v_t_boxed_1946_, v_toPure_1943_, v_____do__lift_1944_);
lean_dec_ref(v_____do__lift_1944_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg(uint8_t v_pu_1948_, uint8_t v_t_1949_, lean_object* v_inst_1950_, lean_object* v_inst_1951_, lean_object* v_arg_1952_){
_start:
{
lean_object* v_toApplicative_1953_; lean_object* v_toBind_1954_; lean_object* v_toPure_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___f_1958_; lean_object* v___x_1959_; 
v_toApplicative_1953_ = lean_ctor_get(v_inst_1951_, 0);
lean_inc_ref(v_toApplicative_1953_);
v_toBind_1954_ = lean_ctor_get(v_inst_1951_, 1);
lean_inc(v_toBind_1954_);
lean_dec_ref(v_inst_1951_);
v_toPure_1955_ = lean_ctor_get(v_toApplicative_1953_, 1);
lean_inc(v_toPure_1955_);
lean_dec_ref(v_toApplicative_1953_);
v___x_1956_ = lean_box(v_pu_1948_);
v___x_1957_ = lean_box(v_t_1949_);
v___f_1958_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1958_, 0, v___x_1956_);
lean_closure_set(v___f_1958_, 1, v_arg_1952_);
lean_closure_set(v___f_1958_, 2, v___x_1957_);
lean_closure_set(v___f_1958_, 3, v_toPure_1955_);
v___x_1959_ = lean_apply_4(v_toBind_1954_, lean_box(0), lean_box(0), v_inst_1950_, v___f_1958_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___boxed(lean_object* v_pu_1960_, lean_object* v_t_1961_, lean_object* v_inst_1962_, lean_object* v_inst_1963_, lean_object* v_arg_1964_){
_start:
{
uint8_t v_pu_boxed_1965_; uint8_t v_t_boxed_1966_; lean_object* v_res_1967_; 
v_pu_boxed_1965_ = lean_unbox(v_pu_1960_);
v_t_boxed_1966_ = lean_unbox(v_t_1961_);
v_res_1967_ = l_Lean_Compiler_LCNF_normArg___redArg(v_pu_boxed_1965_, v_t_boxed_1966_, v_inst_1962_, v_inst_1963_, v_arg_1964_);
return v_res_1967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg(lean_object* v_m_1968_, uint8_t v_pu_1969_, uint8_t v_t_1970_, lean_object* v_inst_1971_, lean_object* v_inst_1972_, lean_object* v_arg_1973_){
_start:
{
lean_object* v_toApplicative_1974_; lean_object* v_toBind_1975_; lean_object* v_toPure_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___f_1979_; lean_object* v___x_1980_; 
v_toApplicative_1974_ = lean_ctor_get(v_inst_1972_, 0);
lean_inc_ref(v_toApplicative_1974_);
v_toBind_1975_ = lean_ctor_get(v_inst_1972_, 1);
lean_inc(v_toBind_1975_);
lean_dec_ref(v_inst_1972_);
v_toPure_1976_ = lean_ctor_get(v_toApplicative_1974_, 1);
lean_inc(v_toPure_1976_);
lean_dec_ref(v_toApplicative_1974_);
v___x_1977_ = lean_box(v_pu_1969_);
v___x_1978_ = lean_box(v_t_1970_);
v___f_1979_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1979_, 0, v___x_1977_);
lean_closure_set(v___f_1979_, 1, v_arg_1973_);
lean_closure_set(v___f_1979_, 2, v___x_1978_);
lean_closure_set(v___f_1979_, 3, v_toPure_1976_);
v___x_1980_ = lean_apply_4(v_toBind_1975_, lean_box(0), lean_box(0), v_inst_1971_, v___f_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___boxed(lean_object* v_m_1981_, lean_object* v_pu_1982_, lean_object* v_t_1983_, lean_object* v_inst_1984_, lean_object* v_inst_1985_, lean_object* v_arg_1986_){
_start:
{
uint8_t v_pu_boxed_1987_; uint8_t v_t_boxed_1988_; lean_object* v_res_1989_; 
v_pu_boxed_1987_ = lean_unbox(v_pu_1982_);
v_t_boxed_1988_ = lean_unbox(v_t_1983_);
v_res_1989_ = l_Lean_Compiler_LCNF_normArg(v_m_1981_, v_pu_boxed_1987_, v_t_boxed_1988_, v_inst_1984_, v_inst_1985_, v_arg_1986_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0(uint8_t v_pu_1990_, lean_object* v_e_1991_, uint8_t v_t_1992_, lean_object* v_toPure_1993_, lean_object* v_____do__lift_1994_){
_start:
{
lean_object* v___x_1995_; lean_object* v___x_1996_; 
v___x_1995_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_1990_, v_____do__lift_1994_, v_e_1991_, v_t_1992_);
v___x_1996_ = lean_apply_2(v_toPure_1993_, lean_box(0), v___x_1995_);
return v___x_1996_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed(lean_object* v_pu_1997_, lean_object* v_e_1998_, lean_object* v_t_1999_, lean_object* v_toPure_2000_, lean_object* v_____do__lift_2001_){
_start:
{
uint8_t v_pu_boxed_2002_; uint8_t v_t_boxed_2003_; lean_object* v_res_2004_; 
v_pu_boxed_2002_ = lean_unbox(v_pu_1997_);
v_t_boxed_2003_ = lean_unbox(v_t_1999_);
v_res_2004_ = l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0(v_pu_boxed_2002_, v_e_1998_, v_t_boxed_2003_, v_toPure_2000_, v_____do__lift_2001_);
lean_dec_ref(v_____do__lift_2001_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg(uint8_t v_pu_2005_, uint8_t v_t_2006_, lean_object* v_inst_2007_, lean_object* v_inst_2008_, lean_object* v_e_2009_){
_start:
{
lean_object* v_toApplicative_2010_; lean_object* v_toBind_2011_; lean_object* v_toPure_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___f_2015_; lean_object* v___x_2016_; 
v_toApplicative_2010_ = lean_ctor_get(v_inst_2008_, 0);
lean_inc_ref(v_toApplicative_2010_);
v_toBind_2011_ = lean_ctor_get(v_inst_2008_, 1);
lean_inc(v_toBind_2011_);
lean_dec_ref(v_inst_2008_);
v_toPure_2012_ = lean_ctor_get(v_toApplicative_2010_, 1);
lean_inc(v_toPure_2012_);
lean_dec_ref(v_toApplicative_2010_);
v___x_2013_ = lean_box(v_pu_2005_);
v___x_2014_ = lean_box(v_t_2006_);
v___f_2015_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2015_, 0, v___x_2013_);
lean_closure_set(v___f_2015_, 1, v_e_2009_);
lean_closure_set(v___f_2015_, 2, v___x_2014_);
lean_closure_set(v___f_2015_, 3, v_toPure_2012_);
v___x_2016_ = lean_apply_4(v_toBind_2011_, lean_box(0), lean_box(0), v_inst_2007_, v___f_2015_);
return v___x_2016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___boxed(lean_object* v_pu_2017_, lean_object* v_t_2018_, lean_object* v_inst_2019_, lean_object* v_inst_2020_, lean_object* v_e_2021_){
_start:
{
uint8_t v_pu_boxed_2022_; uint8_t v_t_boxed_2023_; lean_object* v_res_2024_; 
v_pu_boxed_2022_ = lean_unbox(v_pu_2017_);
v_t_boxed_2023_ = lean_unbox(v_t_2018_);
v_res_2024_ = l_Lean_Compiler_LCNF_normLetValue___redArg(v_pu_boxed_2022_, v_t_boxed_2023_, v_inst_2019_, v_inst_2020_, v_e_2021_);
return v_res_2024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue(lean_object* v_m_2025_, uint8_t v_pu_2026_, uint8_t v_t_2027_, lean_object* v_inst_2028_, lean_object* v_inst_2029_, lean_object* v_e_2030_){
_start:
{
lean_object* v_toApplicative_2031_; lean_object* v_toBind_2032_; lean_object* v_toPure_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___f_2036_; lean_object* v___x_2037_; 
v_toApplicative_2031_ = lean_ctor_get(v_inst_2029_, 0);
lean_inc_ref(v_toApplicative_2031_);
v_toBind_2032_ = lean_ctor_get(v_inst_2029_, 1);
lean_inc(v_toBind_2032_);
lean_dec_ref(v_inst_2029_);
v_toPure_2033_ = lean_ctor_get(v_toApplicative_2031_, 1);
lean_inc(v_toPure_2033_);
lean_dec_ref(v_toApplicative_2031_);
v___x_2034_ = lean_box(v_pu_2026_);
v___x_2035_ = lean_box(v_t_2027_);
v___f_2036_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2036_, 0, v___x_2034_);
lean_closure_set(v___f_2036_, 1, v_e_2030_);
lean_closure_set(v___f_2036_, 2, v___x_2035_);
lean_closure_set(v___f_2036_, 3, v_toPure_2033_);
v___x_2037_ = lean_apply_4(v_toBind_2032_, lean_box(0), lean_box(0), v_inst_2028_, v___f_2036_);
return v___x_2037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___boxed(lean_object* v_m_2038_, lean_object* v_pu_2039_, lean_object* v_t_2040_, lean_object* v_inst_2041_, lean_object* v_inst_2042_, lean_object* v_e_2043_){
_start:
{
uint8_t v_pu_boxed_2044_; uint8_t v_t_boxed_2045_; lean_object* v_res_2046_; 
v_pu_boxed_2044_ = lean_unbox(v_pu_2039_);
v_t_boxed_2045_ = lean_unbox(v_t_2040_);
v_res_2046_ = l_Lean_Compiler_LCNF_normLetValue(v_m_2038_, v_pu_boxed_2044_, v_t_boxed_2045_, v_inst_2041_, v_inst_2042_, v_e_2043_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExprCore(uint8_t v_pu_2047_, lean_object* v_s_2048_, lean_object* v_e_2049_, uint8_t v_translator_2050_){
_start:
{
lean_object* v___x_2051_; 
v___x_2051_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_2047_, v_s_2048_, v_translator_2050_, v_e_2049_);
return v___x_2051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExprCore___boxed(lean_object* v_pu_2052_, lean_object* v_s_2053_, lean_object* v_e_2054_, lean_object* v_translator_2055_){
_start:
{
uint8_t v_pu_boxed_2056_; uint8_t v_translator_boxed_2057_; lean_object* v_res_2058_; 
v_pu_boxed_2056_ = lean_unbox(v_pu_2052_);
v_translator_boxed_2057_ = lean_unbox(v_translator_2055_);
v_res_2058_ = l_Lean_Compiler_LCNF_normExprCore(v_pu_boxed_2056_, v_s_2053_, v_e_2054_, v_translator_boxed_2057_);
lean_dec_ref(v_s_2053_);
return v_res_2058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___lam__0(uint8_t v_pu_2059_, lean_object* v_args_2060_, uint8_t v_t_2061_, lean_object* v_toPure_2062_, lean_object* v_____do__lift_2063_){
_start:
{
lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2064_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_2059_, v_____do__lift_2063_, v_args_2060_, v_t_2061_);
v___x_2065_ = lean_apply_2(v_toPure_2062_, lean_box(0), v___x_2064_);
return v___x_2065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___lam__0___boxed(lean_object* v_pu_2066_, lean_object* v_args_2067_, lean_object* v_t_2068_, lean_object* v_toPure_2069_, lean_object* v_____do__lift_2070_){
_start:
{
uint8_t v_pu_boxed_2071_; uint8_t v_t_boxed_2072_; lean_object* v_res_2073_; 
v_pu_boxed_2071_ = lean_unbox(v_pu_2066_);
v_t_boxed_2072_ = lean_unbox(v_t_2068_);
v_res_2073_ = l_Lean_Compiler_LCNF_normArgs___redArg___lam__0(v_pu_boxed_2071_, v_args_2067_, v_t_boxed_2072_, v_toPure_2069_, v_____do__lift_2070_);
lean_dec_ref(v_____do__lift_2070_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg(uint8_t v_pu_2074_, uint8_t v_t_2075_, lean_object* v_inst_2076_, lean_object* v_inst_2077_, lean_object* v_args_2078_){
_start:
{
lean_object* v_toApplicative_2079_; lean_object* v_toBind_2080_; lean_object* v_toPure_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___f_2084_; lean_object* v___x_2085_; 
v_toApplicative_2079_ = lean_ctor_get(v_inst_2077_, 0);
lean_inc_ref(v_toApplicative_2079_);
v_toBind_2080_ = lean_ctor_get(v_inst_2077_, 1);
lean_inc(v_toBind_2080_);
lean_dec_ref(v_inst_2077_);
v_toPure_2081_ = lean_ctor_get(v_toApplicative_2079_, 1);
lean_inc(v_toPure_2081_);
lean_dec_ref(v_toApplicative_2079_);
v___x_2082_ = lean_box(v_pu_2074_);
v___x_2083_ = lean_box(v_t_2075_);
v___f_2084_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normArgs___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2084_, 0, v___x_2082_);
lean_closure_set(v___f_2084_, 1, v_args_2078_);
lean_closure_set(v___f_2084_, 2, v___x_2083_);
lean_closure_set(v___f_2084_, 3, v_toPure_2081_);
v___x_2085_ = lean_apply_4(v_toBind_2080_, lean_box(0), lean_box(0), v_inst_2076_, v___f_2084_);
return v___x_2085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___boxed(lean_object* v_pu_2086_, lean_object* v_t_2087_, lean_object* v_inst_2088_, lean_object* v_inst_2089_, lean_object* v_args_2090_){
_start:
{
uint8_t v_pu_boxed_2091_; uint8_t v_t_boxed_2092_; lean_object* v_res_2093_; 
v_pu_boxed_2091_ = lean_unbox(v_pu_2086_);
v_t_boxed_2092_ = lean_unbox(v_t_2087_);
v_res_2093_ = l_Lean_Compiler_LCNF_normArgs___redArg(v_pu_boxed_2091_, v_t_boxed_2092_, v_inst_2088_, v_inst_2089_, v_args_2090_);
return v_res_2093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs(lean_object* v_m_2094_, uint8_t v_pu_2095_, uint8_t v_t_2096_, lean_object* v_inst_2097_, lean_object* v_inst_2098_, lean_object* v_args_2099_){
_start:
{
lean_object* v___x_2100_; 
v___x_2100_ = l_Lean_Compiler_LCNF_normArgs___redArg(v_pu_2095_, v_t_2096_, v_inst_2097_, v_inst_2098_, v_args_2099_);
return v___x_2100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___boxed(lean_object* v_m_2101_, lean_object* v_pu_2102_, lean_object* v_t_2103_, lean_object* v_inst_2104_, lean_object* v_inst_2105_, lean_object* v_args_2106_){
_start:
{
uint8_t v_pu_boxed_2107_; uint8_t v_t_boxed_2108_; lean_object* v_res_2109_; 
v_pu_boxed_2107_ = lean_unbox(v_pu_2102_);
v_t_boxed_2108_ = lean_unbox(v_t_2103_);
v_res_2109_ = l_Lean_Compiler_LCNF_normArgs(v_m_2101_, v_pu_boxed_2107_, v_t_boxed_2108_, v_inst_2104_, v_inst_2105_, v_args_2106_);
return v_res_2109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object* v_binderName_2110_, lean_object* v_a_2111_){
_start:
{
lean_object* v___x_2113_; lean_object* v_nextIdx_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v_lctx_2117_; lean_object* v_nextIdx_2118_; lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2129_; 
v___x_2113_ = lean_st_ref_get(v_a_2111_);
v_nextIdx_2114_ = lean_ctor_get(v___x_2113_, 1);
lean_inc(v_nextIdx_2114_);
lean_dec(v___x_2113_);
v___x_2115_ = l_Lean_Name_num___override(v_binderName_2110_, v_nextIdx_2114_);
v___x_2116_ = lean_st_ref_take(v_a_2111_);
v_lctx_2117_ = lean_ctor_get(v___x_2116_, 0);
v_nextIdx_2118_ = lean_ctor_get(v___x_2116_, 1);
v_isSharedCheck_2129_ = !lean_is_exclusive(v___x_2116_);
if (v_isSharedCheck_2129_ == 0)
{
v___x_2120_ = v___x_2116_;
v_isShared_2121_ = v_isSharedCheck_2129_;
goto v_resetjp_2119_;
}
else
{
lean_inc(v_nextIdx_2118_);
lean_inc(v_lctx_2117_);
lean_dec(v___x_2116_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2129_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2125_; 
v___x_2122_ = lean_unsigned_to_nat(1u);
v___x_2123_ = lean_nat_add(v_nextIdx_2118_, v___x_2122_);
lean_dec(v_nextIdx_2118_);
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 1, v___x_2123_);
v___x_2125_ = v___x_2120_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_lctx_2117_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v___x_2123_);
v___x_2125_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
lean_object* v___x_2126_; uint8_t v_tag_2127_; 
v___x_2126_ = lean_st_ref_put(v_a_2111_, v___x_2125_);
v_tag_2127_ = 0;
struct lean_results_1 _res = {v___x_2115_, v_tag_2127_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg___boxed(lean_object* v_binderName_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_){
_start:
{
lean_object* v_res_2133_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_binderName_2130_, v_a_2131_);
v_res_2133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2133_, 0, _res.v0);
}
lean_dec(v_a_2131_);
return v_res_2133_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName(lean_object* v_binderName_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_){
_start:
{
return l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_binderName_2134_, v_a_2136_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___boxed(lean_object* v_binderName_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_){
_start:
{
lean_object* v_res_2148_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName(v_binderName_2142_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
v_res_2148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2148_, 0, _res.v0);
}
lean_dec(v_a_2146_);
lean_dec_ref(v_a_2145_);
lean_dec(v_a_2144_);
lean_dec_ref(v_a_2143_);
return v_res_2148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(lean_object* v_binderName_2149_, lean_object* v_baseName_2150_, lean_object* v_a_2151_){
_start:
{
uint8_t v___x_2153_; 
v___x_2153_ = l_Lean_Name_isAnonymous(v_binderName_2149_);
if (v___x_2153_ == 0)
{
uint8_t v_tag_2154_; 
lean_dec(v_baseName_2150_);
v_tag_2154_ = 0;
struct lean_results_1 _res = {v_binderName_2149_, v_tag_2154_};
return _res;
}
else
{
lean_dec(v_binderName_2149_);
return l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_baseName_2150_, v_a_2151_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg___boxed(lean_object* v_binderName_2157_, lean_object* v_baseName_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_){
_start:
{
lean_object* v_res_2161_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2157_, v_baseName_2158_, v_a_2159_);
v_res_2161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2161_, 0, _res.v0);
}
lean_dec(v_a_2159_);
return v_res_2161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ensureNotAnonymous(lean_object* v_binderName_2162_, lean_object* v_baseName_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_){
_start:
{
return l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2162_, v_baseName_2163_, v_a_2165_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___boxed(lean_object* v_binderName_2171_, lean_object* v_baseName_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_, lean_object* v_a_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_){
_start:
{
lean_object* v_res_2178_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ensureNotAnonymous(v_binderName_2171_, v_baseName_2172_, v_a_2173_, v_a_2174_, v_a_2175_, v_a_2176_);
v_res_2178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2178_, 0, _res.v0);
}
lean_dec(v_a_2176_);
lean_dec_ref(v_a_2175_);
lean_dec(v_a_2174_);
lean_dec_ref(v_a_2173_);
return v_res_2178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(lean_object* v___y_2179_){
_start:
{
lean_object* v___x_2181_; lean_object* v_ngen_2182_; lean_object* v_namePrefix_2183_; lean_object* v_idx_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2214_; 
v___x_2181_ = lean_st_ref_get(v___y_2179_);
v_ngen_2182_ = lean_ctor_get(v___x_2181_, 2);
lean_inc_ref(v_ngen_2182_);
lean_dec(v___x_2181_);
v_namePrefix_2183_ = lean_ctor_get(v_ngen_2182_, 0);
v_idx_2184_ = lean_ctor_get(v_ngen_2182_, 1);
v_isSharedCheck_2214_ = !lean_is_exclusive(v_ngen_2182_);
if (v_isSharedCheck_2214_ == 0)
{
v___x_2186_ = v_ngen_2182_;
v_isShared_2187_ = v_isSharedCheck_2214_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_idx_2184_);
lean_inc(v_namePrefix_2183_);
lean_dec(v_ngen_2182_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2214_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
lean_object* v_r_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2192_; 
lean_inc(v_idx_2184_);
lean_inc(v_namePrefix_2183_);
v_r_2188_ = l_Lean_Name_num___override(v_namePrefix_2183_, v_idx_2184_);
v___x_2189_ = lean_unsigned_to_nat(1u);
v___x_2190_ = lean_nat_add(v_idx_2184_, v___x_2189_);
lean_dec(v_idx_2184_);
if (v_isShared_2187_ == 0)
{
lean_ctor_set(v___x_2186_, 1, v___x_2190_);
v___x_2192_ = v___x_2186_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v_namePrefix_2183_);
lean_ctor_set(v_reuseFailAlloc_2213_, 1, v___x_2190_);
v___x_2192_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
lean_object* v___x_2193_; lean_object* v_env_2194_; lean_object* v_nextMacroScope_2195_; lean_object* v_auxDeclNGen_2196_; lean_object* v_traceState_2197_; lean_object* v_cache_2198_; lean_object* v_recordedDeps_2199_; lean_object* v_messages_2200_; lean_object* v_infoState_2201_; lean_object* v_snapshotTasks_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2211_; 
v___x_2193_ = lean_st_ref_take(v___y_2179_);
v_env_2194_ = lean_ctor_get(v___x_2193_, 0);
v_nextMacroScope_2195_ = lean_ctor_get(v___x_2193_, 1);
v_auxDeclNGen_2196_ = lean_ctor_get(v___x_2193_, 3);
v_traceState_2197_ = lean_ctor_get(v___x_2193_, 4);
v_cache_2198_ = lean_ctor_get(v___x_2193_, 5);
v_recordedDeps_2199_ = lean_ctor_get(v___x_2193_, 6);
v_messages_2200_ = lean_ctor_get(v___x_2193_, 7);
v_infoState_2201_ = lean_ctor_get(v___x_2193_, 8);
v_snapshotTasks_2202_ = lean_ctor_get(v___x_2193_, 9);
v_isSharedCheck_2211_ = !lean_is_exclusive(v___x_2193_);
if (v_isSharedCheck_2211_ == 0)
{
lean_object* v_unused_2212_; 
v_unused_2212_ = lean_ctor_get(v___x_2193_, 2);
lean_dec(v_unused_2212_);
v___x_2204_ = v___x_2193_;
v_isShared_2205_ = v_isSharedCheck_2211_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_snapshotTasks_2202_);
lean_inc(v_infoState_2201_);
lean_inc(v_messages_2200_);
lean_inc(v_recordedDeps_2199_);
lean_inc(v_cache_2198_);
lean_inc(v_traceState_2197_);
lean_inc(v_auxDeclNGen_2196_);
lean_inc(v_nextMacroScope_2195_);
lean_inc(v_env_2194_);
lean_dec(v___x_2193_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2211_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2207_; 
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 2, v___x_2192_);
v___x_2207_ = v___x_2204_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v_env_2194_);
lean_ctor_set(v_reuseFailAlloc_2210_, 1, v_nextMacroScope_2195_);
lean_ctor_set(v_reuseFailAlloc_2210_, 2, v___x_2192_);
lean_ctor_set(v_reuseFailAlloc_2210_, 3, v_auxDeclNGen_2196_);
lean_ctor_set(v_reuseFailAlloc_2210_, 4, v_traceState_2197_);
lean_ctor_set(v_reuseFailAlloc_2210_, 5, v_cache_2198_);
lean_ctor_set(v_reuseFailAlloc_2210_, 6, v_recordedDeps_2199_);
lean_ctor_set(v_reuseFailAlloc_2210_, 7, v_messages_2200_);
lean_ctor_set(v_reuseFailAlloc_2210_, 8, v_infoState_2201_);
lean_ctor_set(v_reuseFailAlloc_2210_, 9, v_snapshotTasks_2202_);
v___x_2207_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
lean_object* v___x_2208_; uint8_t v_tag_2209_; 
v___x_2208_ = lean_st_ref_put(v___y_2179_, v___x_2207_);
v_tag_2209_ = 0;
struct lean_results_1 _res = {v_r_2188_, v_tag_2209_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg___boxed(lean_object* v___y_2215_, lean_object* v___y_2216_){
_start:
{
lean_object* v_res_2217_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(v___y_2215_);
v_res_2217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2217_, 0, _res.v0);
}
lean_dec(v___y_2215_);
return v_res_2217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
lean_object* v___y_2223_; uint8_t v___y_2224_; uint8_t v_tag_2225_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(v___y_2221_);
v___y_2223_ = _res.v0;
v___y_2224_ = _res.v1;
}
v_tag_2225_ = 0;
struct lean_results_1 _res = {v___y_2223_, v_tag_2225_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0___boxed(lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_){
_start:
{
lean_object* v_res_2231_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v___y_2226_, v___y_2227_, v___y_2228_, v___y_2229_);
v_res_2231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2231_, 0, _res.v0);
}
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec_ref(v___y_2226_);
return v_res_2231_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkParam(uint8_t v_pu_2235_, lean_object* v_binderName_2236_, lean_object* v_type_2237_, uint8_t v_borrow_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_){
_start:
{
lean_object* v___y_2244_; uint8_t v___y_2245_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v_a_2239_, v_a_2240_, v_a_2241_, v_a_2242_);
v___y_2244_ = _res.v0;
v___y_2245_ = _res.v1;
}
if (v___y_2245_ == 0)
{
lean_object* v___x_2246_; lean_object* v___y_2247_; uint8_t v___y_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v_lctx_2251_; lean_object* v_nextIdx_2252_; lean_object* v___x_2254_; uint8_t v_isShared_2255_; uint8_t v_isSharedCheck_2262_; 
v___x_2246_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkParam___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2236_, v___x_2246_, v_a_2240_);
v___y_2247_ = _res.v0;
v___y_2248_ = _res.v1;
}
v___x_2249_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2249_, 0, v___y_2244_);
lean_ctor_set(v___x_2249_, 1, v___y_2247_);
lean_ctor_set(v___x_2249_, 2, v_type_2237_);
lean_ctor_set_uint8(v___x_2249_, sizeof(void*)*3, v_borrow_2238_);
v___x_2250_ = lean_st_ref_take(v_a_2240_);
v_lctx_2251_ = lean_ctor_get(v___x_2250_, 0);
v_nextIdx_2252_ = lean_ctor_get(v___x_2250_, 1);
v_isSharedCheck_2262_ = !lean_is_exclusive(v___x_2250_);
if (v_isSharedCheck_2262_ == 0)
{
v___x_2254_ = v___x_2250_;
v_isShared_2255_ = v_isSharedCheck_2262_;
goto v_resetjp_2253_;
}
else
{
lean_inc(v_nextIdx_2252_);
lean_inc(v_lctx_2251_);
lean_dec(v___x_2250_);
v___x_2254_ = lean_box(0);
v_isShared_2255_ = v_isSharedCheck_2262_;
goto v_resetjp_2253_;
}
v_resetjp_2253_:
{
lean_object* v___x_2256_; lean_object* v___x_2258_; 
lean_inc_ref(v___x_2249_);
v___x_2256_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_2235_, v_lctx_2251_, v___x_2249_);
if (v_isShared_2255_ == 0)
{
lean_ctor_set(v___x_2254_, 0, v___x_2256_);
v___x_2258_ = v___x_2254_;
goto v_reusejp_2257_;
}
else
{
lean_object* v_reuseFailAlloc_2261_; 
v_reuseFailAlloc_2261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2261_, 0, v___x_2256_);
lean_ctor_set(v_reuseFailAlloc_2261_, 1, v_nextIdx_2252_);
v___x_2258_ = v_reuseFailAlloc_2261_;
goto v_reusejp_2257_;
}
v_reusejp_2257_:
{
lean_object* v___x_2259_; uint8_t v_tag_2260_; 
v___x_2259_ = lean_st_ref_put(v_a_2240_, v___x_2258_);
v_tag_2260_ = 0;
struct lean_results_1 _res = {v___x_2249_, v_tag_2260_};
return _res;
}
}
}
else
{
uint8_t v_tag_2263_; 
lean_dec_ref(v_type_2237_);
lean_dec(v_binderName_2236_);
v_tag_2263_ = 1;
struct lean_results_1 _res = {v___y_2244_, v_tag_2263_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkParam___boxed(lean_object* v_pu_2264_, lean_object* v_binderName_2265_, lean_object* v_type_2266_, lean_object* v_borrow_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_){
_start:
{
uint8_t v_pu_boxed_2273_; uint8_t v_borrow_boxed_2274_; lean_object* v_res_2275_; 
v_pu_boxed_2273_ = lean_unbox(v_pu_2264_);
v_borrow_boxed_2274_ = lean_unbox(v_borrow_2267_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkParam(v_pu_boxed_2273_, v_binderName_2265_, v_type_2266_, v_borrow_boxed_2274_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_);
v_res_2275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2275_, 0, _res.v0);
}
lean_dec(v_a_2271_);
lean_dec_ref(v_a_2270_);
lean_dec(v_a_2269_);
lean_dec_ref(v_a_2268_);
return v_res_2275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0(lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(v___y_2279_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___boxed(lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_){
_start:
{
lean_object* v_res_2288_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0(v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_);
v_res_2288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2288_, 0, _res.v0);
}
lean_dec(v___y_2286_);
lean_dec_ref(v___y_2285_);
lean_dec(v___y_2284_);
lean_dec_ref(v___y_2283_);
return v_res_2288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDecl(uint8_t v_pu_2292_, lean_object* v_binderName_2293_, lean_object* v_type_2294_, lean_object* v_value_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_){
_start:
{
lean_object* v___y_2301_; uint8_t v___y_2302_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v_a_2296_, v_a_2297_, v_a_2298_, v_a_2299_);
v___y_2301_ = _res.v0;
v___y_2302_ = _res.v1;
}
if (v___y_2302_ == 0)
{
lean_object* v___x_2303_; lean_object* v___y_2304_; uint8_t v___y_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v_lctx_2308_; lean_object* v_nextIdx_2309_; lean_object* v___x_2311_; uint8_t v_isShared_2312_; uint8_t v_isSharedCheck_2319_; 
v___x_2303_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkLetDecl___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2293_, v___x_2303_, v_a_2297_);
v___y_2304_ = _res.v0;
v___y_2305_ = _res.v1;
}
v___x_2306_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2306_, 0, v___y_2301_);
lean_ctor_set(v___x_2306_, 1, v___y_2304_);
lean_ctor_set(v___x_2306_, 2, v_type_2294_);
lean_ctor_set(v___x_2306_, 3, v_value_2295_);
v___x_2307_ = lean_st_ref_take(v_a_2297_);
v_lctx_2308_ = lean_ctor_get(v___x_2307_, 0);
v_nextIdx_2309_ = lean_ctor_get(v___x_2307_, 1);
v_isSharedCheck_2319_ = !lean_is_exclusive(v___x_2307_);
if (v_isSharedCheck_2319_ == 0)
{
v___x_2311_ = v___x_2307_;
v_isShared_2312_ = v_isSharedCheck_2319_;
goto v_resetjp_2310_;
}
else
{
lean_inc(v_nextIdx_2309_);
lean_inc(v_lctx_2308_);
lean_dec(v___x_2307_);
v___x_2311_ = lean_box(0);
v_isShared_2312_ = v_isSharedCheck_2319_;
goto v_resetjp_2310_;
}
v_resetjp_2310_:
{
lean_object* v___x_2313_; lean_object* v___x_2315_; 
lean_inc_ref(v___x_2306_);
v___x_2313_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v_pu_2292_, v_lctx_2308_, v___x_2306_);
if (v_isShared_2312_ == 0)
{
lean_ctor_set(v___x_2311_, 0, v___x_2313_);
v___x_2315_ = v___x_2311_;
goto v_reusejp_2314_;
}
else
{
lean_object* v_reuseFailAlloc_2318_; 
v_reuseFailAlloc_2318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2318_, 0, v___x_2313_);
lean_ctor_set(v_reuseFailAlloc_2318_, 1, v_nextIdx_2309_);
v___x_2315_ = v_reuseFailAlloc_2318_;
goto v_reusejp_2314_;
}
v_reusejp_2314_:
{
lean_object* v___x_2316_; uint8_t v_tag_2317_; 
v___x_2316_ = lean_st_ref_put(v_a_2297_, v___x_2315_);
v_tag_2317_ = 0;
struct lean_results_1 _res = {v___x_2306_, v_tag_2317_};
return _res;
}
}
}
else
{
uint8_t v_tag_2320_; 
lean_dec(v_value_2295_);
lean_dec_ref(v_type_2294_);
lean_dec(v_binderName_2293_);
v_tag_2320_ = 1;
struct lean_results_1 _res = {v___y_2301_, v_tag_2320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDecl___boxed(lean_object* v_pu_2321_, lean_object* v_binderName_2322_, lean_object* v_type_2323_, lean_object* v_value_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_){
_start:
{
uint8_t v_pu_boxed_2330_; lean_object* v_res_2331_; 
v_pu_boxed_2330_ = lean_unbox(v_pu_2321_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v_pu_boxed_2330_, v_binderName_2322_, v_type_2323_, v_value_2324_, v_a_2325_, v_a_2326_, v_a_2327_, v_a_2328_);
v_res_2331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2331_, 0, _res.v0);
}
lean_dec(v_a_2328_);
lean_dec_ref(v_a_2327_);
lean_dec(v_a_2326_);
lean_dec_ref(v_a_2325_);
return v_res_2331_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFunDecl(uint8_t v_pu_2335_, lean_object* v_binderName_2336_, lean_object* v_type_2337_, lean_object* v_params_2338_, lean_object* v_value_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_){
_start:
{
lean_object* v___y_2345_; uint8_t v___y_2346_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v_a_2340_, v_a_2341_, v_a_2342_, v_a_2343_);
v___y_2345_ = _res.v0;
v___y_2346_ = _res.v1;
}
if (v___y_2346_ == 0)
{
lean_object* v___x_2347_; lean_object* v___y_2348_; uint8_t v___y_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v_lctx_2352_; lean_object* v_nextIdx_2353_; lean_object* v___x_2355_; uint8_t v_isShared_2356_; uint8_t v_isSharedCheck_2363_; 
v___x_2347_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkFunDecl___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2336_, v___x_2347_, v_a_2341_);
v___y_2348_ = _res.v0;
v___y_2349_ = _res.v1;
}
v___x_2350_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2350_, 0, v___y_2345_);
lean_ctor_set(v___x_2350_, 1, v___y_2348_);
lean_ctor_set(v___x_2350_, 2, v_params_2338_);
lean_ctor_set(v___x_2350_, 3, v_type_2337_);
lean_ctor_set(v___x_2350_, 4, v_value_2339_);
v___x_2351_ = lean_st_ref_take(v_a_2341_);
v_lctx_2352_ = lean_ctor_get(v___x_2351_, 0);
v_nextIdx_2353_ = lean_ctor_get(v___x_2351_, 1);
v_isSharedCheck_2363_ = !lean_is_exclusive(v___x_2351_);
if (v_isSharedCheck_2363_ == 0)
{
v___x_2355_ = v___x_2351_;
v_isShared_2356_ = v_isSharedCheck_2363_;
goto v_resetjp_2354_;
}
else
{
lean_inc(v_nextIdx_2353_);
lean_inc(v_lctx_2352_);
lean_dec(v___x_2351_);
v___x_2355_ = lean_box(0);
v_isShared_2356_ = v_isSharedCheck_2363_;
goto v_resetjp_2354_;
}
v_resetjp_2354_:
{
lean_object* v___x_2357_; lean_object* v___x_2359_; 
lean_inc_ref(v___x_2350_);
v___x_2357_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v_pu_2335_, v_lctx_2352_, v___x_2350_);
if (v_isShared_2356_ == 0)
{
lean_ctor_set(v___x_2355_, 0, v___x_2357_);
v___x_2359_ = v___x_2355_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2362_; 
v_reuseFailAlloc_2362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2362_, 0, v___x_2357_);
lean_ctor_set(v_reuseFailAlloc_2362_, 1, v_nextIdx_2353_);
v___x_2359_ = v_reuseFailAlloc_2362_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
lean_object* v___x_2360_; uint8_t v_tag_2361_; 
v___x_2360_ = lean_st_ref_put(v_a_2341_, v___x_2359_);
v_tag_2361_ = 0;
struct lean_results_1 _res = {v___x_2350_, v_tag_2361_};
return _res;
}
}
}
else
{
uint8_t v_tag_2364_; 
lean_dec_ref(v_value_2339_);
lean_dec_ref(v_params_2338_);
lean_dec_ref(v_type_2337_);
lean_dec(v_binderName_2336_);
v_tag_2364_ = 1;
struct lean_results_1 _res = {v___y_2345_, v_tag_2364_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFunDecl___boxed(lean_object* v_pu_2365_, lean_object* v_binderName_2366_, lean_object* v_type_2367_, lean_object* v_params_2368_, lean_object* v_value_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_){
_start:
{
uint8_t v_pu_boxed_2375_; lean_object* v_res_2376_; 
v_pu_boxed_2375_ = lean_unbox(v_pu_2365_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFunDecl(v_pu_boxed_2375_, v_binderName_2366_, v_type_2367_, v_params_2368_, v_value_2369_, v_a_2370_, v_a_2371_, v_a_2372_, v_a_2373_);
v_res_2376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2376_, 0, _res.v0);
}
lean_dec(v_a_2373_);
lean_dec_ref(v_a_2372_);
lean_dec(v_a_2371_);
lean_dec_ref(v_a_2370_);
return v_res_2376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDeclErased(uint8_t v_pu_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_, lean_object* v_a_2381_){
_start:
{
lean_object* v___x_2383_; lean_object* v___y_2384_; uint8_t v___y_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; 
v___x_2383_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkLetDecl___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_2383_, v_a_2379_);
v___y_2384_ = _res.v0;
v___y_2385_ = _res.v1;
}
v___x_2386_ = l_Lean_Compiler_LCNF_erasedExpr;
v___x_2387_ = lean_box(1);
return l_Lean_Compiler_LCNF_mkLetDecl(v_pu_2377_, v___y_2384_, v___x_2386_, v___x_2387_, v_a_2378_, v_a_2379_, v_a_2380_, v_a_2381_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDeclErased___boxed(lean_object* v_pu_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_, lean_object* v_a_2395_){
_start:
{
uint8_t v_pu_boxed_2396_; lean_object* v_res_2397_; 
v_pu_boxed_2396_ = lean_unbox(v_pu_2390_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDeclErased(v_pu_boxed_2396_, v_a_2391_, v_a_2392_, v_a_2393_, v_a_2394_);
v_res_2397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2397_, 0, _res.v0);
}
lean_dec(v_a_2394_);
lean_dec_ref(v_a_2393_);
lean_dec(v_a_2392_);
lean_dec_ref(v_a_2391_);
return v_res_2397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkReturnErased(uint8_t v_pu_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_){
_start:
{
lean_object* v___y_2404_; uint8_t v___y_2405_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDeclErased(v_pu_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
v___y_2404_ = _res.v0;
v___y_2405_ = _res.v1;
}
if (v___y_2405_ == 0)
{
lean_object* v_fvarId_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; uint8_t v_tag_2409_; 
v_fvarId_2406_ = lean_ctor_get(v___y_2404_, 0);
lean_inc(v_fvarId_2406_);
v___x_2407_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_2407_, 0, v_fvarId_2406_);
v___x_2408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2408_, 0, v___y_2404_);
lean_ctor_set(v___x_2408_, 1, v___x_2407_);
v_tag_2409_ = 0;
struct lean_results_1 _res = {v___x_2408_, v_tag_2409_};
return _res;
}
else
{
uint8_t v_tag_2410_; 
v_tag_2410_ = 1;
struct lean_results_1 _res = {v___y_2404_, v_tag_2410_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkReturnErased___boxed(lean_object* v_pu_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_){
_start:
{
uint8_t v_pu_boxed_2417_; lean_object* v_res_2418_; 
v_pu_boxed_2417_ = lean_unbox(v_pu_2411_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_boxed_2417_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_);
v_res_2418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2418_, 0, _res.v0);
}
lean_dec(v_a_2415_);
lean_dec_ref(v_a_2414_);
lean_dec(v_a_2413_);
lean_dec_ref(v_a_2412_);
return v_res_2418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(uint8_t v_pu_2419_, lean_object* v_p_2420_, lean_object* v_type_2421_, lean_object* v_a_2422_){
_start:
{
lean_object* v_fvarId_2424_; lean_object* v_binderName_2425_; lean_object* v_type_2426_; uint8_t v_borrow_2427_; size_t v___x_2428_; size_t v___x_2429_; uint8_t v___x_2430_; 
v_fvarId_2424_ = lean_ctor_get(v_p_2420_, 0);
v_binderName_2425_ = lean_ctor_get(v_p_2420_, 1);
v_type_2426_ = lean_ctor_get(v_p_2420_, 2);
v_borrow_2427_ = lean_ctor_get_uint8(v_p_2420_, sizeof(void*)*3);
v___x_2428_ = lean_ptr_addr(v_type_2421_);
v___x_2429_ = lean_ptr_addr(v_type_2426_);
v___x_2430_ = lean_usize_dec_eq(v___x_2428_, v___x_2429_);
if (v___x_2430_ == 0)
{
lean_object* v___x_2432_; uint8_t v_isShared_2433_; uint8_t v_isSharedCheck_2450_; 
lean_inc(v_binderName_2425_);
lean_inc(v_fvarId_2424_);
v_isSharedCheck_2450_ = !lean_is_exclusive(v_p_2420_);
if (v_isSharedCheck_2450_ == 0)
{
lean_object* v_unused_2451_; lean_object* v_unused_2452_; lean_object* v_unused_2453_; 
v_unused_2451_ = lean_ctor_get(v_p_2420_, 2);
lean_dec(v_unused_2451_);
v_unused_2452_ = lean_ctor_get(v_p_2420_, 1);
lean_dec(v_unused_2452_);
v_unused_2453_ = lean_ctor_get(v_p_2420_, 0);
lean_dec(v_unused_2453_);
v___x_2432_ = v_p_2420_;
v_isShared_2433_ = v_isSharedCheck_2450_;
goto v_resetjp_2431_;
}
else
{
lean_dec(v_p_2420_);
v___x_2432_ = lean_box(0);
v_isShared_2433_ = v_isSharedCheck_2450_;
goto v_resetjp_2431_;
}
v_resetjp_2431_:
{
lean_object* v_p_2435_; 
if (v_isShared_2433_ == 0)
{
lean_ctor_set(v___x_2432_, 2, v_type_2421_);
v_p_2435_ = v___x_2432_;
goto v_reusejp_2434_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v_fvarId_2424_);
lean_ctor_set(v_reuseFailAlloc_2449_, 1, v_binderName_2425_);
lean_ctor_set(v_reuseFailAlloc_2449_, 2, v_type_2421_);
lean_ctor_set_uint8(v_reuseFailAlloc_2449_, sizeof(void*)*3, v_borrow_2427_);
v_p_2435_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2434_;
}
v_reusejp_2434_:
{
lean_object* v___x_2436_; lean_object* v_lctx_2437_; lean_object* v_nextIdx_2438_; lean_object* v___x_2440_; uint8_t v_isShared_2441_; uint8_t v_isSharedCheck_2448_; 
v___x_2436_ = lean_st_ref_take(v_a_2422_);
v_lctx_2437_ = lean_ctor_get(v___x_2436_, 0);
v_nextIdx_2438_ = lean_ctor_get(v___x_2436_, 1);
v_isSharedCheck_2448_ = !lean_is_exclusive(v___x_2436_);
if (v_isSharedCheck_2448_ == 0)
{
v___x_2440_ = v___x_2436_;
v_isShared_2441_ = v_isSharedCheck_2448_;
goto v_resetjp_2439_;
}
else
{
lean_inc(v_nextIdx_2438_);
lean_inc(v_lctx_2437_);
lean_dec(v___x_2436_);
v___x_2440_ = lean_box(0);
v_isShared_2441_ = v_isSharedCheck_2448_;
goto v_resetjp_2439_;
}
v_resetjp_2439_:
{
lean_object* v___x_2442_; lean_object* v___x_2444_; 
lean_inc_ref(v_p_2435_);
v___x_2442_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_2419_, v_lctx_2437_, v_p_2435_);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 0, v___x_2442_);
v___x_2444_ = v___x_2440_;
goto v_reusejp_2443_;
}
else
{
lean_object* v_reuseFailAlloc_2447_; 
v_reuseFailAlloc_2447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2447_, 0, v___x_2442_);
lean_ctor_set(v_reuseFailAlloc_2447_, 1, v_nextIdx_2438_);
v___x_2444_ = v_reuseFailAlloc_2447_;
goto v_reusejp_2443_;
}
v_reusejp_2443_:
{
lean_object* v___x_2445_; uint8_t v_tag_2446_; 
v___x_2445_ = lean_st_ref_put(v_a_2422_, v___x_2444_);
v_tag_2446_ = 0;
struct lean_results_1 _res = {v_p_2435_, v_tag_2446_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2454_; 
lean_dec_ref(v_type_2421_);
v_tag_2454_ = 0;
struct lean_results_1 _res = {v_p_2420_, v_tag_2454_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg___boxed(lean_object* v_pu_2455_, lean_object* v_p_2456_, lean_object* v_type_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_){
_start:
{
uint8_t v_pu_boxed_2460_; lean_object* v_res_2461_; 
v_pu_boxed_2460_ = lean_unbox(v_pu_2455_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_boxed_2460_, v_p_2456_, v_type_2457_, v_a_2458_);
v_res_2461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2461_, 0, _res.v0);
}
lean_dec(v_a_2458_);
return v_res_2461_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp(uint8_t v_pu_2462_, lean_object* v_p_2463_, lean_object* v_type_2464_, lean_object* v_a_2465_, lean_object* v_a_2466_, lean_object* v_a_2467_, lean_object* v_a_2468_){
_start:
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_2462_, v_p_2463_, v_type_2464_, v_a_2466_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed(lean_object* v_pu_2472_, lean_object* v_p_2473_, lean_object* v_type_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_){
_start:
{
uint8_t v_pu_boxed_2480_; lean_object* v_res_2481_; 
v_pu_boxed_2480_ = lean_unbox(v_pu_2472_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp(v_pu_boxed_2480_, v_p_2473_, v_type_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_);
v_res_2481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2481_, 0, _res.v0);
}
lean_dec(v_a_2478_);
lean_dec_ref(v_a_2477_);
lean_dec(v_a_2476_);
lean_dec_ref(v_a_2475_);
return v_res_2481_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(uint8_t v_pu_2482_, lean_object* v_p_2483_, uint8_t v_borrow_2484_, lean_object* v_a_2485_){
_start:
{
lean_object* v_fvarId_2487_; lean_object* v_binderName_2488_; lean_object* v_type_2489_; uint8_t v_borrow_2490_; 
v_fvarId_2487_ = lean_ctor_get(v_p_2483_, 0);
v_binderName_2488_ = lean_ctor_get(v_p_2483_, 1);
v_type_2489_ = lean_ctor_get(v_p_2483_, 2);
v_borrow_2490_ = lean_ctor_get_uint8(v_p_2483_, sizeof(void*)*3);
if (v_borrow_2490_ == 0)
{
if (v_borrow_2484_ == 0)
{
uint8_t v_tag_2506_; 
v_tag_2506_ = 0;
struct lean_results_1 _res = {v_p_2483_, v_tag_2506_};
return _res;
}
else
{
lean_inc_ref(v_type_2489_);
lean_inc(v_binderName_2488_);
lean_inc(v_fvarId_2487_);
lean_dec_ref(v_p_2483_);
goto v___jp_2491_;
}
}
else
{
if (v_borrow_2484_ == 0)
{
lean_inc_ref(v_type_2489_);
lean_inc(v_binderName_2488_);
lean_inc(v_fvarId_2487_);
lean_dec_ref(v_p_2483_);
goto v___jp_2491_;
}
else
{
uint8_t v_tag_2507_; 
v_tag_2507_ = 0;
struct lean_results_1 _res = {v_p_2483_, v_tag_2507_};
return _res;
}
}
v___jp_2491_:
{
lean_object* v_p_2492_; lean_object* v___x_2493_; lean_object* v_lctx_2494_; lean_object* v_nextIdx_2495_; lean_object* v___x_2497_; uint8_t v_isShared_2498_; uint8_t v_isSharedCheck_2505_; 
v_p_2492_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_p_2492_, 0, v_fvarId_2487_);
lean_ctor_set(v_p_2492_, 1, v_binderName_2488_);
lean_ctor_set(v_p_2492_, 2, v_type_2489_);
lean_ctor_set_uint8(v_p_2492_, sizeof(void*)*3, v_borrow_2484_);
v___x_2493_ = lean_st_ref_take(v_a_2485_);
v_lctx_2494_ = lean_ctor_get(v___x_2493_, 0);
v_nextIdx_2495_ = lean_ctor_get(v___x_2493_, 1);
v_isSharedCheck_2505_ = !lean_is_exclusive(v___x_2493_);
if (v_isSharedCheck_2505_ == 0)
{
v___x_2497_ = v___x_2493_;
v_isShared_2498_ = v_isSharedCheck_2505_;
goto v_resetjp_2496_;
}
else
{
lean_inc(v_nextIdx_2495_);
lean_inc(v_lctx_2494_);
lean_dec(v___x_2493_);
v___x_2497_ = lean_box(0);
v_isShared_2498_ = v_isSharedCheck_2505_;
goto v_resetjp_2496_;
}
v_resetjp_2496_:
{
lean_object* v___x_2499_; lean_object* v___x_2501_; 
lean_inc_ref(v_p_2492_);
v___x_2499_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_2482_, v_lctx_2494_, v_p_2492_);
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 0, v___x_2499_);
v___x_2501_ = v___x_2497_;
goto v_reusejp_2500_;
}
else
{
lean_object* v_reuseFailAlloc_2504_; 
v_reuseFailAlloc_2504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2504_, 0, v___x_2499_);
lean_ctor_set(v_reuseFailAlloc_2504_, 1, v_nextIdx_2495_);
v___x_2501_ = v_reuseFailAlloc_2504_;
goto v_reusejp_2500_;
}
v_reusejp_2500_:
{
lean_object* v___x_2502_; uint8_t v_tag_2503_; 
v___x_2502_ = lean_st_ref_put(v_a_2485_, v___x_2501_);
v_tag_2503_ = 0;
struct lean_results_1 _res = {v_p_2492_, v_tag_2503_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg___boxed(lean_object* v_pu_2508_, lean_object* v_p_2509_, lean_object* v_borrow_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_){
_start:
{
uint8_t v_pu_boxed_2513_; uint8_t v_borrow_boxed_2514_; lean_object* v_res_2515_; 
v_pu_boxed_2513_ = lean_unbox(v_pu_2508_);
v_borrow_boxed_2514_ = lean_unbox(v_borrow_2510_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(v_pu_boxed_2513_, v_p_2509_, v_borrow_boxed_2514_, v_a_2511_);
v_res_2515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2515_, 0, _res.v0);
}
lean_dec(v_a_2511_);
return v_res_2515_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp(uint8_t v_pu_2516_, lean_object* v_p_2517_, uint8_t v_borrow_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_){
_start:
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(v_pu_2516_, v_p_2517_, v_borrow_2518_, v_a_2520_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___boxed(lean_object* v_pu_2526_, lean_object* v_p_2527_, lean_object* v_borrow_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_){
_start:
{
uint8_t v_pu_boxed_2534_; uint8_t v_borrow_boxed_2535_; lean_object* v_res_2536_; 
v_pu_boxed_2534_ = lean_unbox(v_pu_2526_);
v_borrow_boxed_2535_ = lean_unbox(v_borrow_2528_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp(v_pu_boxed_2534_, v_p_2527_, v_borrow_boxed_2535_, v_a_2529_, v_a_2530_, v_a_2531_, v_a_2532_);
v_res_2536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2536_, 0, _res.v0);
}
lean_dec(v_a_2532_);
lean_dec_ref(v_a_2531_);
lean_dec(v_a_2530_);
lean_dec_ref(v_a_2529_);
return v_res_2536_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t v_pu_2537_, lean_object* v_decl_2538_, lean_object* v_type_2539_, lean_object* v_value_2540_, lean_object* v_a_2541_){
_start:
{
lean_object* v_fvarId_2543_; lean_object* v_binderName_2544_; lean_object* v_type_2545_; lean_object* v_value_2546_; size_t v___x_2562_; size_t v___x_2563_; uint8_t v___x_2564_; 
v_fvarId_2543_ = lean_ctor_get(v_decl_2538_, 0);
v_binderName_2544_ = lean_ctor_get(v_decl_2538_, 1);
v_type_2545_ = lean_ctor_get(v_decl_2538_, 2);
v_value_2546_ = lean_ctor_get(v_decl_2538_, 3);
v___x_2562_ = lean_ptr_addr(v_type_2539_);
v___x_2563_ = lean_ptr_addr(v_type_2545_);
v___x_2564_ = lean_usize_dec_eq(v___x_2562_, v___x_2563_);
if (v___x_2564_ == 0)
{
lean_inc(v_binderName_2544_);
lean_inc(v_fvarId_2543_);
lean_dec_ref(v_decl_2538_);
goto v___jp_2547_;
}
else
{
size_t v___x_2565_; size_t v___x_2566_; uint8_t v___x_2567_; 
v___x_2565_ = lean_ptr_addr(v_value_2540_);
v___x_2566_ = lean_ptr_addr(v_value_2546_);
v___x_2567_ = lean_usize_dec_eq(v___x_2565_, v___x_2566_);
if (v___x_2567_ == 0)
{
lean_inc(v_binderName_2544_);
lean_inc(v_fvarId_2543_);
lean_dec_ref(v_decl_2538_);
goto v___jp_2547_;
}
else
{
uint8_t v_tag_2568_; 
lean_dec(v_value_2540_);
lean_dec_ref(v_type_2539_);
v_tag_2568_ = 0;
struct lean_results_1 _res = {v_decl_2538_, v_tag_2568_};
return _res;
}
}
v___jp_2547_:
{
lean_object* v_decl_2548_; lean_object* v___x_2549_; lean_object* v_lctx_2550_; lean_object* v_nextIdx_2551_; lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2561_; 
v_decl_2548_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_decl_2548_, 0, v_fvarId_2543_);
lean_ctor_set(v_decl_2548_, 1, v_binderName_2544_);
lean_ctor_set(v_decl_2548_, 2, v_type_2539_);
lean_ctor_set(v_decl_2548_, 3, v_value_2540_);
v___x_2549_ = lean_st_ref_take(v_a_2541_);
v_lctx_2550_ = lean_ctor_get(v___x_2549_, 0);
v_nextIdx_2551_ = lean_ctor_get(v___x_2549_, 1);
v_isSharedCheck_2561_ = !lean_is_exclusive(v___x_2549_);
if (v_isSharedCheck_2561_ == 0)
{
v___x_2553_ = v___x_2549_;
v_isShared_2554_ = v_isSharedCheck_2561_;
goto v_resetjp_2552_;
}
else
{
lean_inc(v_nextIdx_2551_);
lean_inc(v_lctx_2550_);
lean_dec(v___x_2549_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2561_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___x_2555_; lean_object* v___x_2557_; 
lean_inc_ref(v_decl_2548_);
v___x_2555_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v_pu_2537_, v_lctx_2550_, v_decl_2548_);
if (v_isShared_2554_ == 0)
{
lean_ctor_set(v___x_2553_, 0, v___x_2555_);
v___x_2557_ = v___x_2553_;
goto v_reusejp_2556_;
}
else
{
lean_object* v_reuseFailAlloc_2560_; 
v_reuseFailAlloc_2560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2560_, 0, v___x_2555_);
lean_ctor_set(v_reuseFailAlloc_2560_, 1, v_nextIdx_2551_);
v___x_2557_ = v_reuseFailAlloc_2560_;
goto v_reusejp_2556_;
}
v_reusejp_2556_:
{
lean_object* v___x_2558_; uint8_t v_tag_2559_; 
v___x_2558_ = lean_st_ref_put(v_a_2541_, v___x_2557_);
v_tag_2559_ = 0;
struct lean_results_1 _res = {v_decl_2548_, v_tag_2559_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg___boxed(lean_object* v_pu_2569_, lean_object* v_decl_2570_, lean_object* v_type_2571_, lean_object* v_value_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_){
_start:
{
uint8_t v_pu_boxed_2575_; lean_object* v_res_2576_; 
v_pu_boxed_2575_ = lean_unbox(v_pu_2569_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_boxed_2575_, v_decl_2570_, v_type_2571_, v_value_2572_, v_a_2573_);
v_res_2576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2576_, 0, _res.v0);
}
lean_dec(v_a_2573_);
return v_res_2576_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp(uint8_t v_pu_2577_, lean_object* v_decl_2578_, lean_object* v_type_2579_, lean_object* v_value_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_){
_start:
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_2577_, v_decl_2578_, v_type_2579_, v_value_2580_, v_a_2582_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed(lean_object* v_pu_2588_, lean_object* v_decl_2589_, lean_object* v_type_2590_, lean_object* v_value_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_){
_start:
{
uint8_t v_pu_boxed_2597_; lean_object* v_res_2598_; 
v_pu_boxed_2597_ = lean_unbox(v_pu_2588_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp(v_pu_boxed_2597_, v_decl_2589_, v_type_2590_, v_value_2591_, v_a_2592_, v_a_2593_, v_a_2594_, v_a_2595_);
v_res_2598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2598_, 0, _res.v0);
}
lean_dec(v_a_2595_);
lean_dec_ref(v_a_2594_);
lean_dec(v_a_2593_);
lean_dec_ref(v_a_2592_);
return v_res_2598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t v_pu_2599_, lean_object* v_decl_2600_, lean_object* v_value_2601_, lean_object* v_a_2602_){
_start:
{
lean_object* v_type_2604_; 
v_type_2604_ = lean_ctor_get(v_decl_2600_, 2);
lean_inc_ref(v_type_2604_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_2599_, v_decl_2600_, v_type_2604_, v_value_2601_, v_a_2602_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg___boxed(lean_object* v_pu_2607_, lean_object* v_decl_2608_, lean_object* v_value_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_){
_start:
{
uint8_t v_pu_boxed_2612_; lean_object* v_res_2613_; 
v_pu_boxed_2612_ = lean_unbox(v_pu_2607_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v_pu_boxed_2612_, v_decl_2608_, v_value_2609_, v_a_2610_);
v_res_2613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2613_, 0, _res.v0);
}
lean_dec(v_a_2610_);
return v_res_2613_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue(uint8_t v_pu_2614_, lean_object* v_decl_2615_, lean_object* v_value_2616_, lean_object* v_a_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_){
_start:
{
return l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v_pu_2614_, v_decl_2615_, v_value_2616_, v_a_2618_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___boxed(lean_object* v_pu_2624_, lean_object* v_decl_2625_, lean_object* v_value_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_){
_start:
{
uint8_t v_pu_boxed_2632_; lean_object* v_res_2633_; 
v_pu_boxed_2632_ = lean_unbox(v_pu_2624_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue(v_pu_boxed_2632_, v_decl_2625_, v_value_2626_, v_a_2627_, v_a_2628_, v_a_2629_, v_a_2630_);
v_res_2633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2633_, 0, _res.v0);
}
lean_dec(v_a_2630_);
lean_dec_ref(v_a_2629_);
lean_dec(v_a_2628_);
lean_dec_ref(v_a_2627_);
return v_res_2633_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t v_pu_2634_, lean_object* v_decl_2635_, lean_object* v_type_2636_, lean_object* v_params_2637_, lean_object* v_value_2638_, lean_object* v_a_2639_){
_start:
{
lean_object* v_fvarId_2641_; lean_object* v_binderName_2642_; lean_object* v_params_2643_; lean_object* v_type_2644_; lean_object* v_value_2645_; size_t v___x_2661_; size_t v___x_2662_; uint8_t v___x_2663_; 
v_fvarId_2641_ = lean_ctor_get(v_decl_2635_, 0);
v_binderName_2642_ = lean_ctor_get(v_decl_2635_, 1);
v_params_2643_ = lean_ctor_get(v_decl_2635_, 2);
v_type_2644_ = lean_ctor_get(v_decl_2635_, 3);
v_value_2645_ = lean_ctor_get(v_decl_2635_, 4);
v___x_2661_ = lean_ptr_addr(v_type_2636_);
v___x_2662_ = lean_ptr_addr(v_type_2644_);
v___x_2663_ = lean_usize_dec_eq(v___x_2661_, v___x_2662_);
if (v___x_2663_ == 0)
{
lean_inc(v_binderName_2642_);
lean_inc(v_fvarId_2641_);
lean_dec_ref(v_decl_2635_);
goto v___jp_2646_;
}
else
{
size_t v___x_2664_; size_t v___x_2665_; uint8_t v___x_2666_; 
v___x_2664_ = lean_ptr_addr(v_params_2637_);
v___x_2665_ = lean_ptr_addr(v_params_2643_);
v___x_2666_ = lean_usize_dec_eq(v___x_2664_, v___x_2665_);
if (v___x_2666_ == 0)
{
lean_inc(v_binderName_2642_);
lean_inc(v_fvarId_2641_);
lean_dec_ref(v_decl_2635_);
goto v___jp_2646_;
}
else
{
size_t v___x_2667_; size_t v___x_2668_; uint8_t v___x_2669_; 
v___x_2667_ = lean_ptr_addr(v_value_2638_);
v___x_2668_ = lean_ptr_addr(v_value_2645_);
v___x_2669_ = lean_usize_dec_eq(v___x_2667_, v___x_2668_);
if (v___x_2669_ == 0)
{
lean_inc(v_binderName_2642_);
lean_inc(v_fvarId_2641_);
lean_dec_ref(v_decl_2635_);
goto v___jp_2646_;
}
else
{
uint8_t v_tag_2670_; 
lean_dec_ref(v_value_2638_);
lean_dec_ref(v_params_2637_);
lean_dec_ref(v_type_2636_);
v_tag_2670_ = 0;
struct lean_results_1 _res = {v_decl_2635_, v_tag_2670_};
return _res;
}
}
}
v___jp_2646_:
{
lean_object* v_decl_2647_; lean_object* v___x_2648_; lean_object* v_lctx_2649_; lean_object* v_nextIdx_2650_; lean_object* v___x_2652_; uint8_t v_isShared_2653_; uint8_t v_isSharedCheck_2660_; 
v_decl_2647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_decl_2647_, 0, v_fvarId_2641_);
lean_ctor_set(v_decl_2647_, 1, v_binderName_2642_);
lean_ctor_set(v_decl_2647_, 2, v_params_2637_);
lean_ctor_set(v_decl_2647_, 3, v_type_2636_);
lean_ctor_set(v_decl_2647_, 4, v_value_2638_);
v___x_2648_ = lean_st_ref_take(v_a_2639_);
v_lctx_2649_ = lean_ctor_get(v___x_2648_, 0);
v_nextIdx_2650_ = lean_ctor_get(v___x_2648_, 1);
v_isSharedCheck_2660_ = !lean_is_exclusive(v___x_2648_);
if (v_isSharedCheck_2660_ == 0)
{
v___x_2652_ = v___x_2648_;
v_isShared_2653_ = v_isSharedCheck_2660_;
goto v_resetjp_2651_;
}
else
{
lean_inc(v_nextIdx_2650_);
lean_inc(v_lctx_2649_);
lean_dec(v___x_2648_);
v___x_2652_ = lean_box(0);
v_isShared_2653_ = v_isSharedCheck_2660_;
goto v_resetjp_2651_;
}
v_resetjp_2651_:
{
lean_object* v___x_2654_; lean_object* v___x_2656_; 
lean_inc_ref(v_decl_2647_);
v___x_2654_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v_pu_2634_, v_lctx_2649_, v_decl_2647_);
if (v_isShared_2653_ == 0)
{
lean_ctor_set(v___x_2652_, 0, v___x_2654_);
v___x_2656_ = v___x_2652_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v___x_2654_);
lean_ctor_set(v_reuseFailAlloc_2659_, 1, v_nextIdx_2650_);
v___x_2656_ = v_reuseFailAlloc_2659_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
lean_object* v___x_2657_; uint8_t v_tag_2658_; 
v___x_2657_ = lean_st_ref_put(v_a_2639_, v___x_2656_);
v_tag_2658_ = 0;
struct lean_results_1 _res = {v_decl_2647_, v_tag_2658_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg___boxed(lean_object* v_pu_2671_, lean_object* v_decl_2672_, lean_object* v_type_2673_, lean_object* v_params_2674_, lean_object* v_value_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_){
_start:
{
uint8_t v_pu_boxed_2678_; lean_object* v_res_2679_; 
v_pu_boxed_2678_ = lean_unbox(v_pu_2671_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_boxed_2678_, v_decl_2672_, v_type_2673_, v_params_2674_, v_value_2675_, v_a_2676_);
v_res_2679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2679_, 0, _res.v0);
}
lean_dec(v_a_2676_);
return v_res_2679_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp(uint8_t v_pu_2680_, lean_object* v_decl_2681_, lean_object* v_type_2682_, lean_object* v_params_2683_, lean_object* v_value_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_){
_start:
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2680_, v_decl_2681_, v_type_2682_, v_params_2683_, v_value_2684_, v_a_2686_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed(lean_object* v_pu_2692_, lean_object* v_decl_2693_, lean_object* v_type_2694_, lean_object* v_params_2695_, lean_object* v_value_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_){
_start:
{
uint8_t v_pu_boxed_2702_; lean_object* v_res_2703_; 
v_pu_boxed_2702_ = lean_unbox(v_pu_2692_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp(v_pu_boxed_2702_, v_decl_2693_, v_type_2694_, v_params_2695_, v_value_2696_, v_a_2697_, v_a_2698_, v_a_2699_, v_a_2700_);
v_res_2703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2703_, 0, _res.v0);
}
lean_dec(v_a_2700_);
lean_dec_ref(v_a_2699_);
lean_dec(v_a_2698_);
lean_dec_ref(v_a_2697_);
return v_res_2703_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg(uint8_t v_pu_2704_, lean_object* v_decl_2705_, lean_object* v_type_2706_, lean_object* v_value_2707_, lean_object* v_a_2708_){
_start:
{
lean_object* v_params_2710_; 
v_params_2710_ = lean_ctor_get(v_decl_2705_, 2);
lean_inc_ref(v_params_2710_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2704_, v_decl_2705_, v_type_2706_, v_params_2710_, v_value_2707_, v_a_2708_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg___boxed(lean_object* v_pu_2713_, lean_object* v_decl_2714_, lean_object* v_type_2715_, lean_object* v_value_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_){
_start:
{
uint8_t v_pu_boxed_2719_; lean_object* v_res_2720_; 
v_pu_boxed_2719_ = lean_unbox(v_pu_2713_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg(v_pu_boxed_2719_, v_decl_2714_, v_type_2715_, v_value_2716_, v_a_2717_);
v_res_2720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2720_, 0, _res.v0);
}
lean_dec(v_a_2717_);
return v_res_2720_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_update_x27(uint8_t v_pu_2721_, lean_object* v_decl_2722_, lean_object* v_type_2723_, lean_object* v_value_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_){
_start:
{
lean_object* v_params_2730_; 
v_params_2730_ = lean_ctor_get(v_decl_2722_, 2);
lean_inc_ref(v_params_2730_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2721_, v_decl_2722_, v_type_2723_, v_params_2730_, v_value_2724_, v_a_2726_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___boxed(lean_object* v_pu_2733_, lean_object* v_decl_2734_, lean_object* v_type_2735_, lean_object* v_value_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_){
_start:
{
uint8_t v_pu_boxed_2742_; lean_object* v_res_2743_; 
v_pu_boxed_2742_ = lean_unbox(v_pu_2733_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_update_x27(v_pu_boxed_2742_, v_decl_2734_, v_type_2735_, v_value_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_);
v_res_2743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2743_, 0, _res.v0);
}
lean_dec(v_a_2740_);
lean_dec_ref(v_a_2739_);
lean_dec(v_a_2738_);
lean_dec_ref(v_a_2737_);
return v_res_2743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg(uint8_t v_pu_2744_, lean_object* v_decl_2745_, lean_object* v_value_2746_, lean_object* v_a_2747_){
_start:
{
lean_object* v_params_2749_; lean_object* v_type_2750_; 
v_params_2749_ = lean_ctor_get(v_decl_2745_, 2);
lean_inc_ref(v_params_2749_);
v_type_2750_ = lean_ctor_get(v_decl_2745_, 3);
lean_inc_ref(v_type_2750_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2744_, v_decl_2745_, v_type_2750_, v_params_2749_, v_value_2746_, v_a_2747_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg___boxed(lean_object* v_pu_2753_, lean_object* v_decl_2754_, lean_object* v_value_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_){
_start:
{
uint8_t v_pu_boxed_2758_; lean_object* v_res_2759_; 
v_pu_boxed_2758_ = lean_unbox(v_pu_2753_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg(v_pu_boxed_2758_, v_decl_2754_, v_value_2755_, v_a_2756_);
v_res_2759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2759_, 0, _res.v0);
}
lean_dec(v_a_2756_);
return v_res_2759_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_updateValue(uint8_t v_pu_2760_, lean_object* v_decl_2761_, lean_object* v_value_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_){
_start:
{
lean_object* v_params_2768_; lean_object* v_type_2769_; 
v_params_2768_ = lean_ctor_get(v_decl_2761_, 2);
lean_inc_ref(v_params_2768_);
v_type_2769_ = lean_ctor_get(v_decl_2761_, 3);
lean_inc_ref(v_type_2769_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2760_, v_decl_2761_, v_type_2769_, v_params_2768_, v_value_2762_, v_a_2764_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___boxed(lean_object* v_pu_2772_, lean_object* v_decl_2773_, lean_object* v_value_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_){
_start:
{
uint8_t v_pu_boxed_2780_; lean_object* v_res_2781_; 
v_pu_boxed_2780_ = lean_unbox(v_pu_2772_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_updateValue(v_pu_boxed_2780_, v_decl_2773_, v_value_2774_, v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_);
v_res_2781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2781_, 0, _res.v0);
}
lean_dec(v_a_2778_);
lean_dec_ref(v_a_2777_);
lean_dec(v_a_2776_);
lean_dec_ref(v_a_2775_);
return v_res_2781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__0(uint8_t v_pu_2782_, lean_object* v_p_2783_, lean_object* v_inst_2784_, lean_object* v_____do__lift_2785_){
_start:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; 
v___x_2786_ = lean_box(v_pu_2782_);
v___x_2787_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed), 8, 3);
lean_closure_set(v___x_2787_, 0, v___x_2786_);
lean_closure_set(v___x_2787_, 1, v_p_2783_);
lean_closure_set(v___x_2787_, 2, v_____do__lift_2785_);
v___x_2788_ = lean_apply_2(v_inst_2784_, lean_box(0), v___x_2787_);
return v___x_2788_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed(lean_object* v_pu_2789_, lean_object* v_p_2790_, lean_object* v_inst_2791_, lean_object* v_____do__lift_2792_){
_start:
{
uint8_t v_pu_boxed_2793_; lean_object* v_res_2794_; 
v_pu_boxed_2793_ = lean_unbox(v_pu_2789_);
v_res_2794_ = l_Lean_Compiler_LCNF_normParam___redArg___lam__0(v_pu_boxed_2793_, v_p_2790_, v_inst_2791_, v_____do__lift_2792_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__1(uint8_t v_pu_2795_, uint8_t v_t_2796_, lean_object* v_type_2797_, lean_object* v_toPure_2798_, lean_object* v_____do__lift_2799_){
_start:
{
lean_object* v___x_2800_; lean_object* v___x_2801_; 
v___x_2800_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_2795_, v_____do__lift_2799_, v_t_2796_, v_type_2797_);
v___x_2801_ = lean_apply_2(v_toPure_2798_, lean_box(0), v___x_2800_);
return v___x_2801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed(lean_object* v_pu_2802_, lean_object* v_t_2803_, lean_object* v_type_2804_, lean_object* v_toPure_2805_, lean_object* v_____do__lift_2806_){
_start:
{
uint8_t v_pu_boxed_2807_; uint8_t v_t_boxed_2808_; lean_object* v_res_2809_; 
v_pu_boxed_2807_ = lean_unbox(v_pu_2802_);
v_t_boxed_2808_ = lean_unbox(v_t_2803_);
v_res_2809_ = l_Lean_Compiler_LCNF_normParam___redArg___lam__1(v_pu_boxed_2807_, v_t_boxed_2808_, v_type_2804_, v_toPure_2805_, v_____do__lift_2806_);
lean_dec_ref(v_____do__lift_2806_);
return v_res_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg(uint8_t v_pu_2810_, uint8_t v_t_2811_, lean_object* v_inst_2812_, lean_object* v_inst_2813_, lean_object* v_inst_2814_, lean_object* v_p_2815_){
_start:
{
lean_object* v_toApplicative_2816_; lean_object* v_toBind_2817_; lean_object* v_type_2818_; lean_object* v_toPure_2819_; lean_object* v___x_2820_; lean_object* v___f_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___f_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v_toApplicative_2816_ = lean_ctor_get(v_inst_2813_, 0);
lean_inc_ref(v_toApplicative_2816_);
v_toBind_2817_ = lean_ctor_get(v_inst_2813_, 1);
lean_inc_n(v_toBind_2817_, 2);
lean_dec_ref(v_inst_2813_);
v_type_2818_ = lean_ctor_get(v_p_2815_, 2);
lean_inc_ref(v_type_2818_);
v_toPure_2819_ = lean_ctor_get(v_toApplicative_2816_, 1);
lean_inc(v_toPure_2819_);
lean_dec_ref(v_toApplicative_2816_);
v___x_2820_ = lean_box(v_pu_2810_);
v___f_2821_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2821_, 0, v___x_2820_);
lean_closure_set(v___f_2821_, 1, v_p_2815_);
lean_closure_set(v___f_2821_, 2, v_inst_2812_);
v___x_2822_ = lean_box(v_pu_2810_);
v___x_2823_ = lean_box(v_t_2811_);
v___f_2824_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2824_, 0, v___x_2822_);
lean_closure_set(v___f_2824_, 1, v___x_2823_);
lean_closure_set(v___f_2824_, 2, v_type_2818_);
lean_closure_set(v___f_2824_, 3, v_toPure_2819_);
v___x_2825_ = lean_apply_4(v_toBind_2817_, lean_box(0), lean_box(0), v_inst_2814_, v___f_2824_);
v___x_2826_ = lean_apply_4(v_toBind_2817_, lean_box(0), lean_box(0), v___x_2825_, v___f_2821_);
return v___x_2826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___boxed(lean_object* v_pu_2827_, lean_object* v_t_2828_, lean_object* v_inst_2829_, lean_object* v_inst_2830_, lean_object* v_inst_2831_, lean_object* v_p_2832_){
_start:
{
uint8_t v_pu_boxed_2833_; uint8_t v_t_boxed_2834_; lean_object* v_res_2835_; 
v_pu_boxed_2833_ = lean_unbox(v_pu_2827_);
v_t_boxed_2834_ = lean_unbox(v_t_2828_);
v_res_2835_ = l_Lean_Compiler_LCNF_normParam___redArg(v_pu_boxed_2833_, v_t_boxed_2834_, v_inst_2829_, v_inst_2830_, v_inst_2831_, v_p_2832_);
return v_res_2835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam(lean_object* v_m_2836_, uint8_t v_pu_2837_, uint8_t v_t_2838_, lean_object* v_inst_2839_, lean_object* v_inst_2840_, lean_object* v_inst_2841_, lean_object* v_p_2842_){
_start:
{
lean_object* v_toApplicative_2843_; lean_object* v_toBind_2844_; lean_object* v_type_2845_; lean_object* v_toPure_2846_; lean_object* v___x_2847_; lean_object* v___f_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___f_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; 
v_toApplicative_2843_ = lean_ctor_get(v_inst_2840_, 0);
lean_inc_ref(v_toApplicative_2843_);
v_toBind_2844_ = lean_ctor_get(v_inst_2840_, 1);
lean_inc_n(v_toBind_2844_, 2);
lean_dec_ref(v_inst_2840_);
v_type_2845_ = lean_ctor_get(v_p_2842_, 2);
lean_inc_ref(v_type_2845_);
v_toPure_2846_ = lean_ctor_get(v_toApplicative_2843_, 1);
lean_inc(v_toPure_2846_);
lean_dec_ref(v_toApplicative_2843_);
v___x_2847_ = lean_box(v_pu_2837_);
v___f_2848_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2848_, 0, v___x_2847_);
lean_closure_set(v___f_2848_, 1, v_p_2842_);
lean_closure_set(v___f_2848_, 2, v_inst_2839_);
v___x_2849_ = lean_box(v_pu_2837_);
v___x_2850_ = lean_box(v_t_2838_);
v___f_2851_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2851_, 0, v___x_2849_);
lean_closure_set(v___f_2851_, 1, v___x_2850_);
lean_closure_set(v___f_2851_, 2, v_type_2845_);
lean_closure_set(v___f_2851_, 3, v_toPure_2846_);
v___x_2852_ = lean_apply_4(v_toBind_2844_, lean_box(0), lean_box(0), v_inst_2841_, v___f_2851_);
v___x_2853_ = lean_apply_4(v_toBind_2844_, lean_box(0), lean_box(0), v___x_2852_, v___f_2848_);
return v___x_2853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___boxed(lean_object* v_m_2854_, lean_object* v_pu_2855_, lean_object* v_t_2856_, lean_object* v_inst_2857_, lean_object* v_inst_2858_, lean_object* v_inst_2859_, lean_object* v_p_2860_){
_start:
{
uint8_t v_pu_boxed_2861_; uint8_t v_t_boxed_2862_; lean_object* v_res_2863_; 
v_pu_boxed_2861_ = lean_unbox(v_pu_2855_);
v_t_boxed_2862_ = lean_unbox(v_t_2856_);
v_res_2863_ = l_Lean_Compiler_LCNF_normParam(v_m_2854_, v_pu_boxed_2861_, v_t_boxed_2862_, v_inst_2857_, v_inst_2858_, v_inst_2859_, v_p_2860_);
return v_res_2863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___redArg(uint8_t v_pu_2864_, uint8_t v_t_2865_, lean_object* v_inst_2866_, lean_object* v_inst_2867_, lean_object* v_inst_2868_, lean_object* v_ps_2869_){
_start:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; 
v___x_2870_ = lean_box(v_pu_2864_);
v___x_2871_ = lean_box(v_t_2865_);
lean_inc_ref(v_inst_2867_);
v___x_2872_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___boxed), 7, 6);
lean_closure_set(v___x_2872_, 0, lean_box(0));
lean_closure_set(v___x_2872_, 1, v___x_2870_);
lean_closure_set(v___x_2872_, 2, v___x_2871_);
lean_closure_set(v___x_2872_, 3, v_inst_2866_);
lean_closure_set(v___x_2872_, 4, v_inst_2867_);
lean_closure_set(v___x_2872_, 5, v_inst_2868_);
v___x_2873_ = lean_unsigned_to_nat(0u);
v___x_2874_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go(lean_box(0), lean_box(0), v_inst_2867_, v___x_2872_, v___x_2873_, v_ps_2869_);
return v___x_2874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___redArg___boxed(lean_object* v_pu_2875_, lean_object* v_t_2876_, lean_object* v_inst_2877_, lean_object* v_inst_2878_, lean_object* v_inst_2879_, lean_object* v_ps_2880_){
_start:
{
uint8_t v_pu_boxed_2881_; uint8_t v_t_boxed_2882_; lean_object* v_res_2883_; 
v_pu_boxed_2881_ = lean_unbox(v_pu_2875_);
v_t_boxed_2882_ = lean_unbox(v_t_2876_);
v_res_2883_ = l_Lean_Compiler_LCNF_normParams___redArg(v_pu_boxed_2881_, v_t_boxed_2882_, v_inst_2877_, v_inst_2878_, v_inst_2879_, v_ps_2880_);
return v_res_2883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams(lean_object* v_m_2884_, uint8_t v_pu_2885_, uint8_t v_t_2886_, lean_object* v_inst_2887_, lean_object* v_inst_2888_, lean_object* v_inst_2889_, lean_object* v_ps_2890_){
_start:
{
lean_object* v___x_2891_; 
v___x_2891_ = l_Lean_Compiler_LCNF_normParams___redArg(v_pu_2885_, v_t_2886_, v_inst_2887_, v_inst_2888_, v_inst_2889_, v_ps_2890_);
return v___x_2891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___boxed(lean_object* v_m_2892_, lean_object* v_pu_2893_, lean_object* v_t_2894_, lean_object* v_inst_2895_, lean_object* v_inst_2896_, lean_object* v_inst_2897_, lean_object* v_ps_2898_){
_start:
{
uint8_t v_pu_boxed_2899_; uint8_t v_t_boxed_2900_; lean_object* v_res_2901_; 
v_pu_boxed_2899_ = lean_unbox(v_pu_2893_);
v_t_boxed_2900_ = lean_unbox(v_t_2894_);
v_res_2901_ = l_Lean_Compiler_LCNF_normParams(v_m_2892_, v_pu_boxed_2899_, v_t_boxed_2900_, v_inst_2895_, v_inst_2896_, v_inst_2897_, v_ps_2898_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0(uint8_t v_pu_2902_, lean_object* v_decl_2903_, lean_object* v_____do__lift_2904_, lean_object* v_inst_2905_, lean_object* v_____do__lift_2906_){
_start:
{
lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2907_ = lean_box(v_pu_2902_);
v___x_2908_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed), 9, 4);
lean_closure_set(v___x_2908_, 0, v___x_2907_);
lean_closure_set(v___x_2908_, 1, v_decl_2903_);
lean_closure_set(v___x_2908_, 2, v_____do__lift_2904_);
lean_closure_set(v___x_2908_, 3, v_____do__lift_2906_);
v___x_2909_ = lean_apply_2(v_inst_2905_, lean_box(0), v___x_2908_);
return v___x_2909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0___boxed(lean_object* v_pu_2910_, lean_object* v_decl_2911_, lean_object* v_____do__lift_2912_, lean_object* v_inst_2913_, lean_object* v_____do__lift_2914_){
_start:
{
uint8_t v_pu_boxed_2915_; lean_object* v_res_2916_; 
v_pu_boxed_2915_ = lean_unbox(v_pu_2910_);
v_res_2916_ = l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0(v_pu_boxed_2915_, v_decl_2911_, v_____do__lift_2912_, v_inst_2913_, v_____do__lift_2914_);
return v_res_2916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1(uint8_t v_pu_2917_, lean_object* v_value_2918_, uint8_t v_t_2919_, lean_object* v_toPure_2920_, lean_object* v_____do__lift_2921_){
_start:
{
lean_object* v___x_2922_; lean_object* v___x_2923_; 
v___x_2922_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_2917_, v_____do__lift_2921_, v_value_2918_, v_t_2919_);
v___x_2923_ = lean_apply_2(v_toPure_2920_, lean_box(0), v___x_2922_);
return v___x_2923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1___boxed(lean_object* v_pu_2924_, lean_object* v_value_2925_, lean_object* v_t_2926_, lean_object* v_toPure_2927_, lean_object* v_____do__lift_2928_){
_start:
{
uint8_t v_pu_boxed_2929_; uint8_t v_t_boxed_2930_; lean_object* v_res_2931_; 
v_pu_boxed_2929_ = lean_unbox(v_pu_2924_);
v_t_boxed_2930_ = lean_unbox(v_t_2926_);
v_res_2931_ = l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1(v_pu_boxed_2929_, v_value_2925_, v_t_boxed_2930_, v_toPure_2927_, v_____do__lift_2928_);
lean_dec_ref(v_____do__lift_2928_);
return v_res_2931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2(uint8_t v_pu_2932_, lean_object* v_decl_2933_, lean_object* v_inst_2934_, lean_object* v_value_2935_, uint8_t v_t_2936_, lean_object* v_toPure_2937_, lean_object* v_toBind_2938_, lean_object* v_inst_2939_, lean_object* v_____do__lift_2940_){
_start:
{
lean_object* v___x_2941_; lean_object* v___f_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___f_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2941_ = lean_box(v_pu_2932_);
v___f_2942_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2942_, 0, v___x_2941_);
lean_closure_set(v___f_2942_, 1, v_decl_2933_);
lean_closure_set(v___f_2942_, 2, v_____do__lift_2940_);
lean_closure_set(v___f_2942_, 3, v_inst_2934_);
v___x_2943_ = lean_box(v_pu_2932_);
v___x_2944_ = lean_box(v_t_2936_);
v___f_2945_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2945_, 0, v___x_2943_);
lean_closure_set(v___f_2945_, 1, v_value_2935_);
lean_closure_set(v___f_2945_, 2, v___x_2944_);
lean_closure_set(v___f_2945_, 3, v_toPure_2937_);
lean_inc(v_toBind_2938_);
v___x_2946_ = lean_apply_4(v_toBind_2938_, lean_box(0), lean_box(0), v_inst_2939_, v___f_2945_);
v___x_2947_ = lean_apply_4(v_toBind_2938_, lean_box(0), lean_box(0), v___x_2946_, v___f_2942_);
return v___x_2947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2___boxed(lean_object* v_pu_2948_, lean_object* v_decl_2949_, lean_object* v_inst_2950_, lean_object* v_value_2951_, lean_object* v_t_2952_, lean_object* v_toPure_2953_, lean_object* v_toBind_2954_, lean_object* v_inst_2955_, lean_object* v_____do__lift_2956_){
_start:
{
uint8_t v_pu_boxed_2957_; uint8_t v_t_boxed_2958_; lean_object* v_res_2959_; 
v_pu_boxed_2957_ = lean_unbox(v_pu_2948_);
v_t_boxed_2958_ = lean_unbox(v_t_2952_);
v_res_2959_ = l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2(v_pu_boxed_2957_, v_decl_2949_, v_inst_2950_, v_value_2951_, v_t_boxed_2958_, v_toPure_2953_, v_toBind_2954_, v_inst_2955_, v_____do__lift_2956_);
return v_res_2959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg(uint8_t v_pu_2960_, uint8_t v_t_2961_, lean_object* v_inst_2962_, lean_object* v_inst_2963_, lean_object* v_inst_2964_, lean_object* v_decl_2965_){
_start:
{
lean_object* v_toApplicative_2966_; lean_object* v_toBind_2967_; lean_object* v_type_2968_; lean_object* v_value_2969_; lean_object* v_toPure_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___f_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___f_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; 
v_toApplicative_2966_ = lean_ctor_get(v_inst_2963_, 0);
lean_inc_ref(v_toApplicative_2966_);
v_toBind_2967_ = lean_ctor_get(v_inst_2963_, 1);
lean_inc_n(v_toBind_2967_, 3);
lean_dec_ref(v_inst_2963_);
v_type_2968_ = lean_ctor_get(v_decl_2965_, 2);
lean_inc_ref(v_type_2968_);
v_value_2969_ = lean_ctor_get(v_decl_2965_, 3);
lean_inc(v_value_2969_);
v_toPure_2970_ = lean_ctor_get(v_toApplicative_2966_, 1);
lean_inc_n(v_toPure_2970_, 2);
lean_dec_ref(v_toApplicative_2966_);
v___x_2971_ = lean_box(v_pu_2960_);
v___x_2972_ = lean_box(v_t_2961_);
lean_inc(v_inst_2964_);
v___f_2973_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_2973_, 0, v___x_2971_);
lean_closure_set(v___f_2973_, 1, v_decl_2965_);
lean_closure_set(v___f_2973_, 2, v_inst_2962_);
lean_closure_set(v___f_2973_, 3, v_value_2969_);
lean_closure_set(v___f_2973_, 4, v___x_2972_);
lean_closure_set(v___f_2973_, 5, v_toPure_2970_);
lean_closure_set(v___f_2973_, 6, v_toBind_2967_);
lean_closure_set(v___f_2973_, 7, v_inst_2964_);
v___x_2974_ = lean_box(v_pu_2960_);
v___x_2975_ = lean_box(v_t_2961_);
v___f_2976_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2976_, 0, v___x_2974_);
lean_closure_set(v___f_2976_, 1, v___x_2975_);
lean_closure_set(v___f_2976_, 2, v_type_2968_);
lean_closure_set(v___f_2976_, 3, v_toPure_2970_);
v___x_2977_ = lean_apply_4(v_toBind_2967_, lean_box(0), lean_box(0), v_inst_2964_, v___f_2976_);
v___x_2978_ = lean_apply_4(v_toBind_2967_, lean_box(0), lean_box(0), v___x_2977_, v___f_2973_);
return v___x_2978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___boxed(lean_object* v_pu_2979_, lean_object* v_t_2980_, lean_object* v_inst_2981_, lean_object* v_inst_2982_, lean_object* v_inst_2983_, lean_object* v_decl_2984_){
_start:
{
uint8_t v_pu_boxed_2985_; uint8_t v_t_boxed_2986_; lean_object* v_res_2987_; 
v_pu_boxed_2985_ = lean_unbox(v_pu_2979_);
v_t_boxed_2986_ = lean_unbox(v_t_2980_);
v_res_2987_ = l_Lean_Compiler_LCNF_normLetDecl___redArg(v_pu_boxed_2985_, v_t_boxed_2986_, v_inst_2981_, v_inst_2982_, v_inst_2983_, v_decl_2984_);
return v_res_2987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl(lean_object* v_m_2988_, uint8_t v_pu_2989_, uint8_t v_t_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_inst_2993_, lean_object* v_decl_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = l_Lean_Compiler_LCNF_normLetDecl___redArg(v_pu_2989_, v_t_2990_, v_inst_2991_, v_inst_2992_, v_inst_2993_, v_decl_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___boxed(lean_object* v_m_2996_, lean_object* v_pu_2997_, lean_object* v_t_2998_, lean_object* v_inst_2999_, lean_object* v_inst_3000_, lean_object* v_inst_3001_, lean_object* v_decl_3002_){
_start:
{
uint8_t v_pu_boxed_3003_; uint8_t v_t_boxed_3004_; lean_object* v_res_3005_; 
v_pu_boxed_3003_ = lean_unbox(v_pu_2997_);
v_t_boxed_3004_ = lean_unbox(v_t_2998_);
v_res_3005_ = l_Lean_Compiler_LCNF_normLetDecl(v_m_2996_, v_pu_boxed_3003_, v_t_boxed_3004_, v_inst_2999_, v_inst_3000_, v_inst_3001_, v_decl_3002_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg(){
_start:
{
lean_object* v___x_3007_; lean_object* v_toApplicative_3008_; lean_object* v_toFunctor_3009_; lean_object* v_toSeq_3010_; lean_object* v_toSeqLeft_3011_; lean_object* v_toSeqRight_3012_; lean_object* v___f_3013_; lean_object* v___f_3014_; lean_object* v___f_3015_; lean_object* v___f_3016_; lean_object* v___x_3017_; lean_object* v___f_3018_; lean_object* v___f_3019_; lean_object* v___f_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v_toApplicative_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3052_; 
v___x_3007_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1, &l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1_once, _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1);
v_toApplicative_3008_ = lean_ctor_get(v___x_3007_, 0);
v_toFunctor_3009_ = lean_ctor_get(v_toApplicative_3008_, 0);
v_toSeq_3010_ = lean_ctor_get(v_toApplicative_3008_, 2);
v_toSeqLeft_3011_ = lean_ctor_get(v_toApplicative_3008_, 3);
v_toSeqRight_3012_ = lean_ctor_get(v_toApplicative_3008_, 4);
v___f_3013_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__2));
v___f_3014_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__3));
lean_inc_ref_n(v_toFunctor_3009_, 2);
v___f_3015_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3015_, 0, v_toFunctor_3009_);
v___f_3016_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3016_, 0, v_toFunctor_3009_);
v___x_3017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3017_, 0, v___f_3015_);
lean_ctor_set(v___x_3017_, 1, v___f_3016_);
lean_inc(v_toSeqRight_3012_);
v___f_3018_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3018_, 0, v_toSeqRight_3012_);
lean_inc(v_toSeqLeft_3011_);
v___f_3019_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3019_, 0, v_toSeqLeft_3011_);
lean_inc(v_toSeq_3010_);
v___f_3020_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3020_, 0, v_toSeq_3010_);
v___x_3021_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3021_, 0, v___x_3017_);
lean_ctor_set(v___x_3021_, 1, v___f_3013_);
lean_ctor_set(v___x_3021_, 2, v___f_3020_);
lean_ctor_set(v___x_3021_, 3, v___f_3019_);
lean_ctor_set(v___x_3021_, 4, v___f_3018_);
v___x_3022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3022_, 0, v___x_3021_);
lean_ctor_set(v___x_3022_, 1, v___f_3014_);
v___x_3023_ = l_StateRefT_x27_instMonad___redArg(v___x_3022_);
v_toApplicative_3024_ = lean_ctor_get(v___x_3023_, 0);
v_isSharedCheck_3052_ = !lean_is_exclusive(v___x_3023_);
if (v_isSharedCheck_3052_ == 0)
{
lean_object* v_unused_3053_; 
v_unused_3053_ = lean_ctor_get(v___x_3023_, 1);
lean_dec(v_unused_3053_);
v___x_3026_ = v___x_3023_;
v_isShared_3027_ = v_isSharedCheck_3052_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_toApplicative_3024_);
lean_dec(v___x_3023_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3052_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
lean_object* v_toFunctor_3028_; lean_object* v_toSeq_3029_; lean_object* v_toSeqLeft_3030_; lean_object* v_toSeqRight_3031_; lean_object* v___x_3033_; uint8_t v_isShared_3034_; uint8_t v_isSharedCheck_3050_; 
v_toFunctor_3028_ = lean_ctor_get(v_toApplicative_3024_, 0);
v_toSeq_3029_ = lean_ctor_get(v_toApplicative_3024_, 2);
v_toSeqLeft_3030_ = lean_ctor_get(v_toApplicative_3024_, 3);
v_toSeqRight_3031_ = lean_ctor_get(v_toApplicative_3024_, 4);
v_isSharedCheck_3050_ = !lean_is_exclusive(v_toApplicative_3024_);
if (v_isSharedCheck_3050_ == 0)
{
lean_object* v_unused_3051_; 
v_unused_3051_ = lean_ctor_get(v_toApplicative_3024_, 1);
lean_dec(v_unused_3051_);
v___x_3033_ = v_toApplicative_3024_;
v_isShared_3034_ = v_isSharedCheck_3050_;
goto v_resetjp_3032_;
}
else
{
lean_inc(v_toSeqRight_3031_);
lean_inc(v_toSeqLeft_3030_);
lean_inc(v_toSeq_3029_);
lean_inc(v_toFunctor_3028_);
lean_dec(v_toApplicative_3024_);
v___x_3033_ = lean_box(0);
v_isShared_3034_ = v_isSharedCheck_3050_;
goto v_resetjp_3032_;
}
v_resetjp_3032_:
{
lean_object* v___f_3035_; lean_object* v___f_3036_; lean_object* v___f_3037_; lean_object* v___f_3038_; lean_object* v___x_3039_; lean_object* v___f_3040_; lean_object* v___f_3041_; lean_object* v___f_3042_; lean_object* v___x_3044_; 
v___f_3035_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__4));
v___f_3036_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__5));
lean_inc_ref(v_toFunctor_3028_);
v___f_3037_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3037_, 0, v_toFunctor_3028_);
v___f_3038_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3038_, 0, v_toFunctor_3028_);
v___x_3039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3039_, 0, v___f_3037_);
lean_ctor_set(v___x_3039_, 1, v___f_3038_);
v___f_3040_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3040_, 0, v_toSeqRight_3031_);
v___f_3041_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3041_, 0, v_toSeqLeft_3030_);
v___f_3042_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3042_, 0, v_toSeq_3029_);
if (v_isShared_3034_ == 0)
{
lean_ctor_set(v___x_3033_, 4, v___f_3040_);
lean_ctor_set(v___x_3033_, 3, v___f_3041_);
lean_ctor_set(v___x_3033_, 2, v___f_3042_);
lean_ctor_set(v___x_3033_, 1, v___f_3035_);
lean_ctor_set(v___x_3033_, 0, v___x_3039_);
v___x_3044_ = v___x_3033_;
goto v_reusejp_3043_;
}
else
{
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v___x_3039_);
lean_ctor_set(v_reuseFailAlloc_3049_, 1, v___f_3035_);
lean_ctor_set(v_reuseFailAlloc_3049_, 2, v___f_3042_);
lean_ctor_set(v_reuseFailAlloc_3049_, 3, v___f_3041_);
lean_ctor_set(v_reuseFailAlloc_3049_, 4, v___f_3040_);
v___x_3044_ = v_reuseFailAlloc_3049_;
goto v_reusejp_3043_;
}
v_reusejp_3043_:
{
lean_object* v___x_3046_; 
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 1, v___f_3036_);
lean_ctor_set(v___x_3026_, 0, v___x_3044_);
v___x_3046_ = v___x_3026_;
goto v_reusejp_3045_;
}
else
{
lean_object* v_reuseFailAlloc_3048_; 
v_reuseFailAlloc_3048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3048_, 0, v___x_3044_);
lean_ctor_set(v_reuseFailAlloc_3048_, 1, v___f_3036_);
v___x_3046_ = v_reuseFailAlloc_3048_;
goto v_reusejp_3045_;
}
v_reusejp_3045_:
{
lean_object* v___x_3047_; 
v___x_3047_ = lean_alloc_closure((void*)(l_ReaderT_read___boxed), 4, 3);
lean_closure_set(v___x_3047_, 0, lean_box(0));
lean_closure_set(v___x_3047_, 1, lean_box(0));
lean_closure_set(v___x_3047_, 2, v___x_3046_);
return v___x_3047_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg___boxed(lean_object* v___dummy_3054_){
_start:
{
lean_object* v_res_3055_; 
v_res_3055_ = l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg();
return v_res_3055_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0(void){
_start:
{
lean_object* v___x_3056_; 
v___x_3056_ = l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg();
return v___x_3056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM(uint8_t v_pu_3057_, uint8_t v_t_3058_){
_start:
{
lean_object* v___x_3059_; 
v___x_3059_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0, &l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0_once, _init_l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0);
return v___x_3059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___boxed(lean_object* v_pu_3060_, lean_object* v_t_3061_){
_start:
{
uint8_t v_pu_boxed_3062_; uint8_t v_t_boxed_3063_; lean_object* v_res_3064_; 
v_pu_boxed_3062_ = lean_unbox(v_pu_3060_);
v_t_boxed_3063_ = lean_unbox(v_t_3061_);
v_res_3064_ = l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM(v_pu_boxed_3062_, v_t_boxed_3063_);
return v_res_3064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___redArg(uint8_t v_pu_3065_, lean_object* v_inst_3066_, lean_object* v_result_3067_, lean_object* v_x_3068_){
_start:
{
if (!lean_is_scalar(v_result_3067_))
{
lean_object* v_fvarId_3069_; lean_object* v___x_3070_; 
lean_dec(v_inst_3066_);
v_fvarId_3069_ = lean_ctor_get(v_result_3067_, 0);
lean_inc(v_fvarId_3069_);
lean_dec_ref_known(v_result_3067_, 1);
v___x_3070_ = lean_apply_1(v_x_3068_, v_fvarId_3069_);
return v___x_3070_;
}
else
{
lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; 
lean_dec(v_x_3068_);
v___x_3071_ = lean_box(v_pu_3065_);
v___x_3072_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_mkReturnErased___boxed), 6, 1);
lean_closure_set(v___x_3072_, 0, v___x_3071_);
v___x_3073_ = lean_apply_2(v_inst_3066_, lean_box(0), v___x_3072_);
return v___x_3073_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___redArg___boxed(lean_object* v_pu_3074_, lean_object* v_inst_3075_, lean_object* v_result_3076_, lean_object* v_x_3077_){
_start:
{
uint8_t v_pu_boxed_3078_; lean_object* v_res_3079_; 
v_pu_boxed_3078_ = lean_unbox(v_pu_3074_);
v_res_3079_ = l_Lean_Compiler_LCNF_withNormFVarResult___redArg(v_pu_boxed_3078_, v_inst_3075_, v_result_3076_, v_x_3077_);
return v_res_3079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult(lean_object* v_m_3080_, uint8_t v_pu_3081_, lean_object* v_inst_3082_, lean_object* v_inst_3083_, lean_object* v_result_3084_, lean_object* v_x_3085_){
_start:
{
if (!lean_is_scalar(v_result_3084_))
{
lean_object* v_fvarId_3086_; lean_object* v___x_3087_; 
lean_dec(v_inst_3082_);
v_fvarId_3086_ = lean_ctor_get(v_result_3084_, 0);
lean_inc(v_fvarId_3086_);
lean_dec_ref_known(v_result_3084_, 1);
v___x_3087_ = lean_apply_1(v_x_3085_, v_fvarId_3086_);
return v___x_3087_;
}
else
{
lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; 
lean_dec(v_x_3085_);
v___x_3088_ = lean_box(v_pu_3081_);
v___x_3089_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_mkReturnErased___boxed), 6, 1);
lean_closure_set(v___x_3089_, 0, v___x_3088_);
v___x_3090_ = lean_apply_2(v_inst_3082_, lean_box(0), v___x_3089_);
return v___x_3090_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___boxed(lean_object* v_m_3091_, lean_object* v_pu_3092_, lean_object* v_inst_3093_, lean_object* v_inst_3094_, lean_object* v_result_3095_, lean_object* v_x_3096_){
_start:
{
uint8_t v_pu_boxed_3097_; lean_object* v_res_3098_; 
v_pu_boxed_3097_ = lean_unbox(v_pu_3092_);
v_res_3098_ = l_Lean_Compiler_LCNF_withNormFVarResult(v_m_3091_, v_pu_boxed_3097_, v_inst_3093_, v_inst_3094_, v_result_3095_, v_x_3096_);
lean_dec_ref(v_inst_3094_);
return v_res_3098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(uint8_t v_pu_3099_, uint8_t v_t_3100_, lean_object* v_args_3101_, lean_object* v___y_3102_){
_start:
{
lean_object* v___x_3104_; uint8_t v_tag_3105_; 
v___x_3104_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_3099_, v___y_3102_, v_args_3101_, v_t_3100_);
v_tag_3105_ = 0;
struct lean_results_1 _res = {v___x_3104_, v_tag_3105_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg___boxed(lean_object* v_pu_3106_, lean_object* v_t_3107_, lean_object* v_args_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_){
_start:
{
uint8_t v_pu_boxed_3111_; uint8_t v_t_boxed_3112_; lean_object* v_res_3113_; 
v_pu_boxed_3111_ = lean_unbox(v_pu_3106_);
v_t_boxed_3112_ = lean_unbox(v_t_3107_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_boxed_3111_, v_t_boxed_3112_, v_args_3108_, v___y_3109_);
v_res_3113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3113_, 0, _res.v0);
}
lean_dec_ref(v___y_3109_);
return v_res_3113_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(uint8_t v_pu_3114_, uint8_t v_t_3115_, lean_object* v_i_3116_, lean_object* v_as_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_){
_start:
{
lean_object* v___x_3121_; uint8_t v___x_3122_; 
v___x_3121_ = lean_array_get_size(v_as_3117_);
v___x_3122_ = lean_nat_dec_lt(v_i_3116_, v___x_3121_);
if (v___x_3122_ == 0)
{
uint8_t v_tag_3123_; 
lean_dec(v_i_3116_);
v_tag_3123_ = 0;
struct lean_results_1 _res = {v_as_3117_, v_tag_3123_};
return _res;
}
else
{
lean_object* v_a_3124_; lean_object* v_type_3125_; lean_object* v___x_3126_; lean_object* v___y_3127_; uint8_t v___y_3128_; 
v_a_3124_ = lean_array_fget_borrowed(v_as_3117_, v_i_3116_);
v_type_3125_ = lean_ctor_get(v_a_3124_, 2);
lean_inc_ref(v_type_3125_);
v___x_3126_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3114_, v___y_3118_, v_t_3115_, v_type_3125_);
lean_inc(v_a_3124_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_3114_, v_a_3124_, v___x_3126_, v___y_3119_);
v___y_3127_ = _res.v0;
v___y_3128_ = _res.v1;
}
if (v___y_3128_ == 0)
{
size_t v___x_3129_; size_t v___x_3130_; uint8_t v___x_3131_; 
v___x_3129_ = lean_ptr_addr(v_a_3124_);
v___x_3130_ = lean_ptr_addr(v___y_3127_);
v___x_3131_ = lean_usize_dec_eq(v___x_3129_, v___x_3130_);
if (v___x_3131_ == 0)
{
lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
v___x_3132_ = lean_unsigned_to_nat(1u);
v___x_3133_ = lean_nat_add(v_i_3116_, v___x_3132_);
v___x_3134_ = lean_array_fset(v_as_3117_, v_i_3116_, v___y_3127_);
lean_dec(v_i_3116_);
v_i_3116_ = v___x_3133_;
v_as_3117_ = v___x_3134_;
goto _start;
}
else
{
lean_object* v___x_3137_; lean_object* v___x_3138_; 
lean_dec(v___y_3127_);
v___x_3137_ = lean_unsigned_to_nat(1u);
v___x_3138_ = lean_nat_add(v_i_3116_, v___x_3137_);
lean_dec(v_i_3116_);
v_i_3116_ = v___x_3138_;
goto _start;
}
}
else
{
uint8_t v_tag_3141_; 
lean_dec_ref(v_as_3117_);
lean_dec(v_i_3116_);
v_tag_3141_ = 1;
struct lean_results_1 _res = {v___y_3127_, v_tag_3141_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg___boxed(lean_object* v_pu_3142_, lean_object* v_t_3143_, lean_object* v_i_3144_, lean_object* v_as_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_){
_start:
{
uint8_t v_pu_boxed_3149_; uint8_t v_t_boxed_3150_; lean_object* v_res_3151_; 
v_pu_boxed_3149_ = lean_unbox(v_pu_3142_);
v_t_boxed_3150_ = lean_unbox(v_t_3143_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(v_pu_boxed_3149_, v_t_boxed_3150_, v_i_3144_, v_as_3145_, v___y_3146_, v___y_3147_);
v_res_3151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3151_, 0, _res.v0);
}
lean_dec(v___y_3147_);
lean_dec_ref(v___y_3146_);
return v_res_3151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(uint8_t v_pu_3152_, uint8_t v_t_3153_, lean_object* v_ps_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_){
_start:
{
lean_object* v___x_3161_; 
v___x_3161_ = lean_unsigned_to_nat(0u);
return l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(v_pu_3152_, v_t_3153_, v___x_3161_, v_ps_3154_, v___y_3155_, v___y_3157_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg___boxed(lean_object* v_pu_3164_, lean_object* v_t_3165_, lean_object* v_ps_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_){
_start:
{
uint8_t v_pu_boxed_3173_; uint8_t v_t_boxed_3174_; lean_object* v_res_3175_; 
v_pu_boxed_3173_ = lean_unbox(v_pu_3164_);
v_t_boxed_3174_ = lean_unbox(v_t_3165_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_boxed_3173_, v_t_boxed_3174_, v_ps_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_);
v_res_3175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3175_, 0, _res.v0);
}
lean_dec(v___y_3171_);
lean_dec_ref(v___y_3170_);
lean_dec(v___y_3169_);
lean_dec_ref(v___y_3168_);
lean_dec_ref(v___y_3167_);
return v_res_3175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(uint8_t v_pu_3176_, uint8_t v_t_3177_, lean_object* v_decl_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_){
_start:
{
lean_object* v_type_3182_; lean_object* v_value_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; 
v_type_3182_ = lean_ctor_get(v_decl_3178_, 2);
v_value_3183_ = lean_ctor_get(v_decl_3178_, 3);
lean_inc_ref(v_type_3182_);
v___x_3184_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3176_, v___y_3179_, v_t_3177_, v_type_3182_);
lean_inc(v_value_3183_);
v___x_3185_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_3176_, v___y_3179_, v_value_3183_, v_t_3177_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_3176_, v_decl_3178_, v___x_3184_, v___x_3185_, v___y_3180_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg___boxed(lean_object* v_pu_3188_, lean_object* v_t_3189_, lean_object* v_decl_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_){
_start:
{
uint8_t v_pu_boxed_3194_; uint8_t v_t_boxed_3195_; lean_object* v_res_3196_; 
v_pu_boxed_3194_ = lean_unbox(v_pu_3188_);
v_t_boxed_3195_ = lean_unbox(v_t_3189_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(v_pu_boxed_3194_, v_t_boxed_3195_, v_decl_3190_, v___y_3191_, v___y_3192_);
v_res_3196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3196_, 0, _res.v0);
}
lean_dec(v___y_3192_);
lean_dec_ref(v___y_3191_);
return v_res_3196_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(uint8_t v_pu_3197_, uint8_t v_t_3198_, lean_object* v_i_3199_, lean_object* v_as_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_){
_start:
{
lean_object* v___x_3207_; uint8_t v___x_3208_; 
v___x_3207_ = lean_array_get_size(v_as_3200_);
v___x_3208_ = lean_nat_dec_lt(v_i_3199_, v___x_3207_);
if (v___x_3208_ == 0)
{
uint8_t v_tag_3209_; 
lean_dec(v_i_3199_);
v_tag_3209_ = 0;
struct lean_results_1 _res = {v_as_3200_, v_tag_3209_};
return _res;
}
else
{
lean_object* v_a_3210_; lean_object* v_a_3212_; 
v_a_3210_ = lean_array_fget_borrowed(v_as_3200_, v_i_3199_);
switch(lean_obj_tag(v_a_3210_))
{
case 0:
{
lean_object* v_params_3225_; lean_object* v_code_3226_; lean_object* v___y_3227_; uint8_t v___y_3228_; 
v_params_3225_ = lean_ctor_get(v_a_3210_, 1);
v_code_3226_ = lean_ctor_get(v_a_3210_, 2);
lean_inc_ref(v_params_3225_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_3197_, v_t_3198_, v_params_3225_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_);
v___y_3227_ = _res.v0;
v___y_3228_ = _res.v1;
}
if (v___y_3228_ == 0)
{
lean_object* v___y_3229_; uint8_t v___y_3230_; 
lean_inc_ref(v_code_3226_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3197_, v_t_3198_, v_code_3226_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_);
v___y_3229_ = _res.v0;
v___y_3230_ = _res.v1;
}
if (v___y_3230_ == 0)
{
lean_object* v___x_3231_; 
lean_inc_ref(v_a_3210_);
v___x_3231_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(v_pu_3197_, v_a_3210_, v___y_3227_, v___y_3229_);
v_a_3212_ = v___x_3231_;
goto v___jp_3211_;
}
else
{
uint8_t v_tag_3232_; 
lean_dec(v___y_3227_);
lean_dec_ref(v_as_3200_);
lean_dec(v_i_3199_);
v_tag_3232_ = 1;
struct lean_results_1 _res = {v___y_3229_, v_tag_3232_};
return _res;
}
}
else
{
uint8_t v_tag_3233_; 
lean_dec_ref(v_as_3200_);
lean_dec(v_i_3199_);
v_tag_3233_ = 1;
struct lean_results_1 _res = {v___y_3227_, v_tag_3233_};
return _res;
}
}
case 1:
{
lean_object* v_code_3234_; lean_object* v___y_3235_; uint8_t v___y_3236_; 
v_code_3234_ = lean_ctor_get(v_a_3210_, 1);
lean_inc_ref(v_code_3234_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3197_, v_t_3198_, v_code_3234_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_);
v___y_3235_ = _res.v0;
v___y_3236_ = _res.v1;
}
if (v___y_3236_ == 0)
{
lean_object* v___x_3237_; 
lean_inc_ref(v_a_3210_);
v___x_3237_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_3210_, v___y_3235_);
v_a_3212_ = v___x_3237_;
goto v___jp_3211_;
}
else
{
uint8_t v_tag_3238_; 
lean_dec_ref(v_as_3200_);
lean_dec(v_i_3199_);
v_tag_3238_ = 1;
struct lean_results_1 _res = {v___y_3235_, v_tag_3238_};
return _res;
}
}
case 2:
{
lean_object* v_code_3239_; lean_object* v___y_3240_; uint8_t v___y_3241_; 
v_code_3239_ = lean_ctor_get(v_a_3210_, 0);
lean_inc_ref(v_code_3239_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3197_, v_t_3198_, v_code_3239_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_);
v___y_3240_ = _res.v0;
v___y_3241_ = _res.v1;
}
if (v___y_3241_ == 0)
{
lean_object* v___x_3242_; 
lean_inc_ref(v_a_3210_);
v___x_3242_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_3210_, v___y_3240_);
v_a_3212_ = v___x_3242_;
goto v___jp_3211_;
}
else
{
uint8_t v_tag_3243_; 
lean_dec_ref(v_as_3200_);
lean_dec(v_i_3199_);
v_tag_3243_ = 1;
struct lean_results_1 _res = {v___y_3240_, v_tag_3243_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3211_:
{
size_t v___x_3213_; size_t v___x_3214_; uint8_t v___x_3215_; 
v___x_3213_ = lean_ptr_addr(v_a_3210_);
v___x_3214_ = lean_ptr_addr(v_a_3212_);
v___x_3215_ = lean_usize_dec_eq(v___x_3213_, v___x_3214_);
if (v___x_3215_ == 0)
{
lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___x_3216_ = lean_unsigned_to_nat(1u);
v___x_3217_ = lean_nat_add(v_i_3199_, v___x_3216_);
v___x_3218_ = lean_array_fset(v_as_3200_, v_i_3199_, v_a_3212_);
lean_dec(v_i_3199_);
v_i_3199_ = v___x_3217_;
v_as_3200_ = v___x_3218_;
goto _start;
}
else
{
lean_object* v___x_3221_; lean_object* v___x_3222_; 
lean_dec_ref(v_a_3212_);
v___x_3221_ = lean_unsigned_to_nat(1u);
v___x_3222_ = lean_nat_add(v_i_3199_, v___x_3221_);
lean_dec(v_i_3199_);
v_i_3199_ = v___x_3222_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normCodeImp(uint8_t v_pu_3244_, uint8_t v_t_3245_, lean_object* v_code_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_, lean_object* v_a_3250_, lean_object* v_a_3251_){
_start:
{
switch(lean_ptr_tag(v_code_3246_))
{
case 0:
{
lean_object* v_decl_3253_; lean_object* v_k_3254_; lean_object* v___y_3255_; uint8_t v___y_3256_; 
v_decl_3253_ = lean_ctor_get(v_code_3246_, 0);
v_k_3254_ = lean_ctor_get(v_code_3246_, 1);
lean_inc_ref(v_decl_3253_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(v_pu_3244_, v_t_3245_, v_decl_3253_, v_a_3247_, v_a_3249_);
v___y_3255_ = _res.v0;
v___y_3256_ = _res.v1;
}
if (v___y_3256_ == 0)
{
lean_object* v___y_3257_; uint8_t v___y_3258_; 
lean_inc_ref(v_k_3254_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3254_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3257_ = _res.v0;
v___y_3258_ = _res.v1;
}
if (v___y_3258_ == 0)
{
size_t v___x_3259_; size_t v___x_3260_; uint8_t v___x_3261_; 
v___x_3259_ = lean_ptr_addr(v_k_3254_);
v___x_3260_ = lean_ptr_addr(v___y_3257_);
v___x_3261_ = lean_usize_dec_eq(v___x_3259_, v___x_3260_);
if (v___x_3261_ == 0)
{
lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3269_; 
v_isSharedCheck_3269_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3269_ == 0)
{
lean_object* v_unused_3270_; lean_object* v_unused_3271_; 
v_unused_3270_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3270_);
v_unused_3271_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3271_);
v___x_3263_ = v_code_3246_;
v_isShared_3264_ = v_isSharedCheck_3269_;
goto v_resetjp_3262_;
}
else
{
lean_dec(v_code_3246_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3269_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v___x_3266_; 
if (v_isShared_3264_ == 0)
{
lean_ctor_set(v___x_3263_, 1, v___y_3257_);
lean_ctor_set(v___x_3263_, 0, v___y_3255_);
v___x_3266_ = v___x_3263_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3268_; 
v_reuseFailAlloc_3268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3268_, 0, v___y_3255_);
lean_ctor_set(v_reuseFailAlloc_3268_, 1, v___y_3257_);
v___x_3266_ = v_reuseFailAlloc_3268_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
uint8_t v_tag_3267_; 
v_tag_3267_ = 0;
struct lean_results_1 _res = {v___x_3266_, v_tag_3267_};
return _res;
}
}
}
else
{
size_t v___x_3272_; size_t v___x_3273_; uint8_t v___x_3274_; 
v___x_3272_ = lean_ptr_addr(v_decl_3253_);
v___x_3273_ = lean_ptr_addr(v___y_3255_);
v___x_3274_ = lean_usize_dec_eq(v___x_3272_, v___x_3273_);
if (v___x_3274_ == 0)
{
lean_object* v___x_3276_; uint8_t v_isShared_3277_; uint8_t v_isSharedCheck_3282_; 
v_isSharedCheck_3282_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3282_ == 0)
{
lean_object* v_unused_3283_; lean_object* v_unused_3284_; 
v_unused_3283_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3283_);
v_unused_3284_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3284_);
v___x_3276_ = v_code_3246_;
v_isShared_3277_ = v_isSharedCheck_3282_;
goto v_resetjp_3275_;
}
else
{
lean_dec(v_code_3246_);
v___x_3276_ = lean_box(0);
v_isShared_3277_ = v_isSharedCheck_3282_;
goto v_resetjp_3275_;
}
v_resetjp_3275_:
{
lean_object* v___x_3279_; 
if (v_isShared_3277_ == 0)
{
lean_ctor_set(v___x_3276_, 1, v___y_3257_);
lean_ctor_set(v___x_3276_, 0, v___y_3255_);
v___x_3279_ = v___x_3276_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v___y_3255_);
lean_ctor_set(v_reuseFailAlloc_3281_, 1, v___y_3257_);
v___x_3279_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
uint8_t v_tag_3280_; 
v_tag_3280_ = 0;
struct lean_results_1 _res = {v___x_3279_, v_tag_3280_};
return _res;
}
}
}
else
{
uint8_t v_tag_3285_; 
lean_dec(v___y_3257_);
lean_dec(v___y_3255_);
v_tag_3285_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3285_};
return _res;
}
}
}
else
{
lean_dec(v___y_3255_);
lean_dec_ref_known(v_code_3246_, 2);
struct lean_results_1 _res = {v___y_3257_, v___y_3258_};
return _res;
}
}
else
{
uint8_t v_tag_3286_; 
lean_dec_ref_known(v_code_3246_, 2);
v_tag_3286_ = 1;
struct lean_results_1 _res = {v___y_3255_, v_tag_3286_};
return _res;
}
}
case 1:
{
lean_object* v_decl_3287_; lean_object* v_k_3288_; lean_object* v___y_3289_; uint8_t v___y_3290_; 
v_decl_3287_ = lean_ctor_get(v_code_3246_, 0);
v_k_3288_ = lean_ctor_get(v_code_3246_, 1);
lean_inc_ref(v_decl_3287_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normFunDeclImp(v_pu_3244_, v_t_3245_, v_decl_3287_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3289_ = _res.v0;
v___y_3290_ = _res.v1;
}
if (v___y_3290_ == 0)
{
lean_object* v___y_3291_; uint8_t v___y_3292_; 
lean_inc_ref(v_k_3288_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3288_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3291_ = _res.v0;
v___y_3292_ = _res.v1;
}
if (v___y_3292_ == 0)
{
size_t v___x_3293_; size_t v___x_3294_; uint8_t v___x_3295_; 
v___x_3293_ = lean_ptr_addr(v_k_3288_);
v___x_3294_ = lean_ptr_addr(v___y_3291_);
v___x_3295_ = lean_usize_dec_eq(v___x_3293_, v___x_3294_);
if (v___x_3295_ == 0)
{
lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3303_; 
v_isSharedCheck_3303_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3303_ == 0)
{
lean_object* v_unused_3304_; lean_object* v_unused_3305_; 
v_unused_3304_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3304_);
v_unused_3305_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3305_);
v___x_3297_ = v_code_3246_;
v_isShared_3298_ = v_isSharedCheck_3303_;
goto v_resetjp_3296_;
}
else
{
lean_dec(v_code_3246_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3303_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v___x_3300_; 
if (v_isShared_3298_ == 0)
{
lean_ctor_set(v___x_3297_, 1, v___y_3291_);
lean_ctor_set(v___x_3297_, 0, v___y_3289_);
v___x_3300_ = v___x_3297_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3302_; 
v_reuseFailAlloc_3302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3302_, 0, v___y_3289_);
lean_ctor_set(v_reuseFailAlloc_3302_, 1, v___y_3291_);
v___x_3300_ = v_reuseFailAlloc_3302_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
uint8_t v_tag_3301_; 
v_tag_3301_ = 0;
struct lean_results_1 _res = {v___x_3300_, v_tag_3301_};
return _res;
}
}
}
else
{
size_t v___x_3306_; size_t v___x_3307_; uint8_t v___x_3308_; 
v___x_3306_ = lean_ptr_addr(v_decl_3287_);
v___x_3307_ = lean_ptr_addr(v___y_3289_);
v___x_3308_ = lean_usize_dec_eq(v___x_3306_, v___x_3307_);
if (v___x_3308_ == 0)
{
lean_object* v___x_3310_; uint8_t v_isShared_3311_; uint8_t v_isSharedCheck_3316_; 
v_isSharedCheck_3316_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3316_ == 0)
{
lean_object* v_unused_3317_; lean_object* v_unused_3318_; 
v_unused_3317_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3317_);
v_unused_3318_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3318_);
v___x_3310_ = v_code_3246_;
v_isShared_3311_ = v_isSharedCheck_3316_;
goto v_resetjp_3309_;
}
else
{
lean_dec(v_code_3246_);
v___x_3310_ = lean_box(0);
v_isShared_3311_ = v_isSharedCheck_3316_;
goto v_resetjp_3309_;
}
v_resetjp_3309_:
{
lean_object* v___x_3313_; 
if (v_isShared_3311_ == 0)
{
lean_ctor_set(v___x_3310_, 1, v___y_3291_);
lean_ctor_set(v___x_3310_, 0, v___y_3289_);
v___x_3313_ = v___x_3310_;
goto v_reusejp_3312_;
}
else
{
lean_object* v_reuseFailAlloc_3315_; 
v_reuseFailAlloc_3315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3315_, 0, v___y_3289_);
lean_ctor_set(v_reuseFailAlloc_3315_, 1, v___y_3291_);
v___x_3313_ = v_reuseFailAlloc_3315_;
goto v_reusejp_3312_;
}
v_reusejp_3312_:
{
uint8_t v_tag_3314_; 
v_tag_3314_ = 0;
struct lean_results_1 _res = {v___x_3313_, v_tag_3314_};
return _res;
}
}
}
else
{
uint8_t v_tag_3319_; 
lean_dec(v___y_3291_);
lean_dec(v___y_3289_);
v_tag_3319_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3319_};
return _res;
}
}
}
else
{
lean_dec(v___y_3289_);
lean_dec_ref_known(v_code_3246_, 2);
struct lean_results_1 _res = {v___y_3291_, v___y_3292_};
return _res;
}
}
else
{
uint8_t v_tag_3320_; 
lean_dec_ref_known(v_code_3246_, 2);
v_tag_3320_ = 1;
struct lean_results_1 _res = {v___y_3289_, v_tag_3320_};
return _res;
}
}
case 2:
{
lean_object* v_decl_3321_; lean_object* v_k_3322_; lean_object* v___y_3323_; uint8_t v___y_3324_; 
v_decl_3321_ = lean_ctor_get(v_code_3246_, 0);
v_k_3322_ = lean_ctor_get(v_code_3246_, 1);
lean_inc_ref(v_decl_3321_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normFunDeclImp(v_pu_3244_, v_t_3245_, v_decl_3321_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3323_ = _res.v0;
v___y_3324_ = _res.v1;
}
if (v___y_3324_ == 0)
{
lean_object* v___y_3325_; uint8_t v___y_3326_; 
lean_inc_ref(v_k_3322_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3322_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3325_ = _res.v0;
v___y_3326_ = _res.v1;
}
if (v___y_3326_ == 0)
{
size_t v___x_3327_; size_t v___x_3328_; uint8_t v___x_3329_; 
v___x_3327_ = lean_ptr_addr(v_k_3322_);
v___x_3328_ = lean_ptr_addr(v___y_3325_);
v___x_3329_ = lean_usize_dec_eq(v___x_3327_, v___x_3328_);
if (v___x_3329_ == 0)
{
lean_object* v___x_3331_; uint8_t v_isShared_3332_; uint8_t v_isSharedCheck_3337_; 
v_isSharedCheck_3337_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3337_ == 0)
{
lean_object* v_unused_3338_; lean_object* v_unused_3339_; 
v_unused_3338_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3338_);
v_unused_3339_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3339_);
v___x_3331_ = v_code_3246_;
v_isShared_3332_ = v_isSharedCheck_3337_;
goto v_resetjp_3330_;
}
else
{
lean_dec(v_code_3246_);
v___x_3331_ = lean_box(0);
v_isShared_3332_ = v_isSharedCheck_3337_;
goto v_resetjp_3330_;
}
v_resetjp_3330_:
{
lean_object* v___x_3334_; 
if (v_isShared_3332_ == 0)
{
lean_ctor_set(v___x_3331_, 1, v___y_3325_);
lean_ctor_set(v___x_3331_, 0, v___y_3323_);
v___x_3334_ = v___x_3331_;
goto v_reusejp_3333_;
}
else
{
lean_object* v_reuseFailAlloc_3336_; 
v_reuseFailAlloc_3336_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3336_, 0, v___y_3323_);
lean_ctor_set(v_reuseFailAlloc_3336_, 1, v___y_3325_);
v___x_3334_ = v_reuseFailAlloc_3336_;
goto v_reusejp_3333_;
}
v_reusejp_3333_:
{
uint8_t v_tag_3335_; 
v_tag_3335_ = 0;
struct lean_results_1 _res = {v___x_3334_, v_tag_3335_};
return _res;
}
}
}
else
{
size_t v___x_3340_; size_t v___x_3341_; uint8_t v___x_3342_; 
v___x_3340_ = lean_ptr_addr(v_decl_3321_);
v___x_3341_ = lean_ptr_addr(v___y_3323_);
v___x_3342_ = lean_usize_dec_eq(v___x_3340_, v___x_3341_);
if (v___x_3342_ == 0)
{
lean_object* v___x_3344_; uint8_t v_isShared_3345_; uint8_t v_isSharedCheck_3350_; 
v_isSharedCheck_3350_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3350_ == 0)
{
lean_object* v_unused_3351_; lean_object* v_unused_3352_; 
v_unused_3351_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3351_);
v_unused_3352_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3352_);
v___x_3344_ = v_code_3246_;
v_isShared_3345_ = v_isSharedCheck_3350_;
goto v_resetjp_3343_;
}
else
{
lean_dec(v_code_3246_);
v___x_3344_ = lean_box(0);
v_isShared_3345_ = v_isSharedCheck_3350_;
goto v_resetjp_3343_;
}
v_resetjp_3343_:
{
lean_object* v___x_3347_; 
if (v_isShared_3345_ == 0)
{
lean_ctor_set(v___x_3344_, 1, v___y_3325_);
lean_ctor_set(v___x_3344_, 0, v___y_3323_);
v___x_3347_ = v___x_3344_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3349_; 
v_reuseFailAlloc_3349_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3349_, 0, v___y_3323_);
lean_ctor_set(v_reuseFailAlloc_3349_, 1, v___y_3325_);
v___x_3347_ = v_reuseFailAlloc_3349_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
uint8_t v_tag_3348_; 
v_tag_3348_ = 0;
struct lean_results_1 _res = {v___x_3347_, v_tag_3348_};
return _res;
}
}
}
else
{
uint8_t v_tag_3353_; 
lean_dec(v___y_3325_);
lean_dec(v___y_3323_);
v_tag_3353_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3353_};
return _res;
}
}
}
else
{
lean_dec(v___y_3323_);
lean_dec_ref_known(v_code_3246_, 2);
struct lean_results_1 _res = {v___y_3325_, v___y_3326_};
return _res;
}
}
else
{
uint8_t v_tag_3354_; 
lean_dec_ref_known(v_code_3246_, 2);
v_tag_3354_ = 1;
struct lean_results_1 _res = {v___y_3323_, v_tag_3354_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_3355_; lean_object* v_args_3356_; lean_object* v___x_3357_; 
v_fvarId_3355_ = lean_ctor_get(v_code_3246_, 0);
v_args_3356_ = lean_ctor_get(v_code_3246_, 1);
lean_inc(v_fvarId_3355_);
v___x_3357_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_fvarId_3355_, v_t_3245_);
if (!lean_is_scalar(v___x_3357_))
{
lean_object* v_fvarId_3358_; lean_object* v___y_3359_; uint8_t v___y_3360_; 
v_fvarId_3358_ = lean_ctor_get(v___x_3357_, 0);
lean_inc(v_fvarId_3358_);
lean_dec_ref_known(v___x_3357_, 1);
lean_inc_ref(v_args_3356_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_3244_, v_t_3245_, v_args_3356_, v_a_3247_);
v___y_3359_ = _res.v0;
v___y_3360_ = _res.v1;
}
if (v___y_3360_ == 0)
{
uint8_t v___x_3361_; 
v___x_3361_ = l_Lean_instBEqFVarId_beq(v_fvarId_3355_, v_fvarId_3358_);
if (v___x_3361_ == 0)
{
lean_object* v___x_3363_; uint8_t v_isShared_3364_; uint8_t v_isSharedCheck_3369_; 
v_isSharedCheck_3369_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3369_ == 0)
{
lean_object* v_unused_3370_; lean_object* v_unused_3371_; 
v_unused_3370_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3370_);
v_unused_3371_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3371_);
v___x_3363_ = v_code_3246_;
v_isShared_3364_ = v_isSharedCheck_3369_;
goto v_resetjp_3362_;
}
else
{
lean_dec(v_code_3246_);
v___x_3363_ = lean_box(0);
v_isShared_3364_ = v_isSharedCheck_3369_;
goto v_resetjp_3362_;
}
v_resetjp_3362_:
{
lean_object* v___x_3366_; 
if (v_isShared_3364_ == 0)
{
lean_ctor_set(v___x_3363_, 1, v___y_3359_);
lean_ctor_set(v___x_3363_, 0, v_fvarId_3358_);
v___x_3366_ = v___x_3363_;
goto v_reusejp_3365_;
}
else
{
lean_object* v_reuseFailAlloc_3368_; 
v_reuseFailAlloc_3368_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3368_, 0, v_fvarId_3358_);
lean_ctor_set(v_reuseFailAlloc_3368_, 1, v___y_3359_);
v___x_3366_ = v_reuseFailAlloc_3368_;
goto v_reusejp_3365_;
}
v_reusejp_3365_:
{
uint8_t v_tag_3367_; 
v_tag_3367_ = 0;
struct lean_results_1 _res = {v___x_3366_, v_tag_3367_};
return _res;
}
}
}
else
{
size_t v___x_3372_; size_t v___x_3373_; uint8_t v___x_3374_; 
v___x_3372_ = lean_ptr_addr(v_args_3356_);
v___x_3373_ = lean_ptr_addr(v___y_3359_);
v___x_3374_ = lean_usize_dec_eq(v___x_3372_, v___x_3373_);
if (v___x_3374_ == 0)
{
lean_object* v___x_3376_; uint8_t v_isShared_3377_; uint8_t v_isSharedCheck_3382_; 
v_isSharedCheck_3382_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3382_ == 0)
{
lean_object* v_unused_3383_; lean_object* v_unused_3384_; 
v_unused_3383_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3383_);
v_unused_3384_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3384_);
v___x_3376_ = v_code_3246_;
v_isShared_3377_ = v_isSharedCheck_3382_;
goto v_resetjp_3375_;
}
else
{
lean_dec(v_code_3246_);
v___x_3376_ = lean_box(0);
v_isShared_3377_ = v_isSharedCheck_3382_;
goto v_resetjp_3375_;
}
v_resetjp_3375_:
{
lean_object* v___x_3379_; 
if (v_isShared_3377_ == 0)
{
lean_ctor_set(v___x_3376_, 1, v___y_3359_);
lean_ctor_set(v___x_3376_, 0, v_fvarId_3358_);
v___x_3379_ = v___x_3376_;
goto v_reusejp_3378_;
}
else
{
lean_object* v_reuseFailAlloc_3381_; 
v_reuseFailAlloc_3381_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3381_, 0, v_fvarId_3358_);
lean_ctor_set(v_reuseFailAlloc_3381_, 1, v___y_3359_);
v___x_3379_ = v_reuseFailAlloc_3381_;
goto v_reusejp_3378_;
}
v_reusejp_3378_:
{
uint8_t v_tag_3380_; 
v_tag_3380_ = 0;
struct lean_results_1 _res = {v___x_3379_, v_tag_3380_};
return _res;
}
}
}
else
{
uint8_t v_tag_3385_; 
lean_dec(v___y_3359_);
lean_dec(v_fvarId_3358_);
v_tag_3385_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3385_};
return _res;
}
}
}
else
{
uint8_t v_tag_3386_; 
lean_dec(v_fvarId_3358_);
lean_dec_ref_known(v_code_3246_, 2);
v_tag_3386_ = 1;
struct lean_results_1 _res = {v___y_3359_, v_tag_3386_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_3246_, 2);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
case 4:
{
lean_object* v_cases_3389_; lean_object* v_typeName_3390_; lean_object* v_resultType_3391_; lean_object* v_discr_3392_; lean_object* v_alts_3393_; lean_object* v___x_3395_; uint8_t v_isShared_3396_; uint8_t v_isSharedCheck_3426_; 
v_cases_3389_ = lean_ctor_get(v_code_3246_, 0);
lean_inc_ref(v_cases_3389_);
v_typeName_3390_ = lean_ctor_get(v_cases_3389_, 0);
v_resultType_3391_ = lean_ctor_get(v_cases_3389_, 1);
v_discr_3392_ = lean_ctor_get(v_cases_3389_, 2);
v_alts_3393_ = lean_ctor_get(v_cases_3389_, 3);
v_isSharedCheck_3426_ = !lean_is_exclusive(v_cases_3389_);
if (v_isSharedCheck_3426_ == 0)
{
v___x_3395_ = v_cases_3389_;
v_isShared_3396_ = v_isSharedCheck_3426_;
goto v_resetjp_3394_;
}
else
{
lean_inc(v_alts_3393_);
lean_inc(v_discr_3392_);
lean_inc(v_resultType_3391_);
lean_inc(v_typeName_3390_);
lean_dec(v_cases_3389_);
v___x_3395_ = lean_box(0);
v_isShared_3396_ = v_isSharedCheck_3426_;
goto v_resetjp_3394_;
}
v_resetjp_3394_:
{
lean_object* v___x_3397_; lean_object* v___x_3398_; 
lean_inc_ref(v_resultType_3391_);
v___x_3397_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3244_, v_a_3247_, v_t_3245_, v_resultType_3391_);
lean_inc(v_discr_3392_);
v___x_3398_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_discr_3392_, v_t_3245_);
if (!lean_is_scalar(v___x_3398_))
{
lean_object* v_fvarId_3399_; lean_object* v___x_3401_; uint8_t v_isShared_3402_; uint8_t v_isSharedCheck_3423_; 
v_fvarId_3399_ = lean_ctor_get(v___x_3398_, 0);
v_isSharedCheck_3423_ = !lean_is_exclusive(v___x_3398_);
if (v_isSharedCheck_3423_ == 0)
{
v___x_3401_ = v___x_3398_;
v_isShared_3402_ = v_isSharedCheck_3423_;
goto v_resetjp_3400_;
}
else
{
lean_inc(v_fvarId_3399_);
lean_dec(v___x_3398_);
v___x_3401_ = lean_box(0);
v_isShared_3402_ = v_isSharedCheck_3423_;
goto v_resetjp_3400_;
}
v_resetjp_3400_:
{
lean_object* v___x_3403_; lean_object* v___y_3404_; uint8_t v___y_3405_; 
v___x_3403_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_3393_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(v_pu_3244_, v_t_3245_, v___x_3403_, v_alts_3393_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3404_ = _res.v0;
v___y_3405_ = _res.v1;
}
if (v___y_3405_ == 0)
{
size_t v___x_3414_; size_t v___x_3415_; uint8_t v___x_3416_; 
v___x_3414_ = lean_ptr_addr(v_alts_3393_);
lean_dec_ref(v_alts_3393_);
v___x_3415_ = lean_ptr_addr(v___y_3404_);
v___x_3416_ = lean_usize_dec_eq(v___x_3414_, v___x_3415_);
if (v___x_3416_ == 0)
{
lean_dec(v_discr_3392_);
lean_dec_ref(v_resultType_3391_);
lean_dec_ref_known(v_code_3246_, 1);
goto v___jp_3406_;
}
else
{
size_t v___x_3417_; size_t v___x_3418_; uint8_t v___x_3419_; 
v___x_3417_ = lean_ptr_addr(v_resultType_3391_);
lean_dec_ref(v_resultType_3391_);
v___x_3418_ = lean_ptr_addr(v___x_3397_);
v___x_3419_ = lean_usize_dec_eq(v___x_3417_, v___x_3418_);
if (v___x_3419_ == 0)
{
lean_dec(v_discr_3392_);
lean_dec_ref_known(v_code_3246_, 1);
goto v___jp_3406_;
}
else
{
uint8_t v___x_3420_; 
v___x_3420_ = l_Lean_instBEqFVarId_beq(v_discr_3392_, v_fvarId_3399_);
lean_dec(v_discr_3392_);
if (v___x_3420_ == 0)
{
lean_dec_ref_known(v_code_3246_, 1);
goto v___jp_3406_;
}
else
{
uint8_t v_tag_3421_; 
lean_dec(v___y_3404_);
lean_del_object(v___x_3401_);
lean_dec(v_fvarId_3399_);
lean_dec_ref(v___x_3397_);
lean_del_object(v___x_3395_);
lean_dec(v_typeName_3390_);
v_tag_3421_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3421_};
return _res;
}
}
}
v___jp_3406_:
{
lean_object* v___x_3408_; 
if (v_isShared_3396_ == 0)
{
lean_ctor_set(v___x_3395_, 3, v___y_3404_);
lean_ctor_set(v___x_3395_, 2, v_fvarId_3399_);
lean_ctor_set(v___x_3395_, 1, v___x_3397_);
v___x_3408_ = v___x_3395_;
goto v_reusejp_3407_;
}
else
{
lean_object* v_reuseFailAlloc_3413_; 
v_reuseFailAlloc_3413_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3413_, 0, v_typeName_3390_);
lean_ctor_set(v_reuseFailAlloc_3413_, 1, v___x_3397_);
lean_ctor_set(v_reuseFailAlloc_3413_, 2, v_fvarId_3399_);
lean_ctor_set(v_reuseFailAlloc_3413_, 3, v___y_3404_);
v___x_3408_ = v_reuseFailAlloc_3413_;
goto v_reusejp_3407_;
}
v_reusejp_3407_:
{
lean_object* v___x_3410_; 
if (v_isShared_3402_ == 0)
{
lean_ctor_set_tag(v___x_3401_, 4);
lean_ctor_set(v___x_3401_, 0, v___x_3408_);
v___x_3410_ = v___x_3401_;
goto v_reusejp_3409_;
}
else
{
lean_object* v_reuseFailAlloc_3412_; 
v_reuseFailAlloc_3412_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3412_, 0, v___x_3408_);
v___x_3410_ = v_reuseFailAlloc_3412_;
goto v_reusejp_3409_;
}
v_reusejp_3409_:
{
uint8_t v_tag_3411_; 
v_tag_3411_ = 0;
struct lean_results_1 _res = {v___x_3410_, v_tag_3411_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3422_; 
lean_del_object(v___x_3401_);
lean_dec(v_fvarId_3399_);
lean_dec_ref(v___x_3397_);
lean_del_object(v___x_3395_);
lean_dec_ref(v_alts_3393_);
lean_dec(v_discr_3392_);
lean_dec_ref(v_resultType_3391_);
lean_dec(v_typeName_3390_);
lean_dec_ref_known(v_code_3246_, 1);
v_tag_3422_ = 1;
struct lean_results_1 _res = {v___y_3404_, v_tag_3422_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_3397_);
lean_del_object(v___x_3395_);
lean_dec_ref(v_alts_3393_);
lean_dec(v_discr_3392_);
lean_dec_ref(v_resultType_3391_);
lean_dec(v_typeName_3390_);
lean_dec_ref_known(v_code_3246_, 1);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
}
case 5:
{
lean_object* v_fvarId_3427_; lean_object* v___x_3428_; 
v_fvarId_3427_ = lean_ctor_get(v_code_3246_, 0);
lean_inc(v_fvarId_3427_);
v___x_3428_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_fvarId_3427_, v_t_3245_);
if (!lean_is_scalar(v___x_3428_))
{
lean_object* v_fvarId_3429_; uint8_t v___x_3430_; 
v_fvarId_3429_ = lean_ctor_get(v___x_3428_, 0);
lean_inc(v_fvarId_3429_);
lean_dec_ref_known(v___x_3428_, 1);
v___x_3430_ = l_Lean_instBEqFVarId_beq(v_fvarId_3427_, v_fvarId_3429_);
if (v___x_3430_ == 0)
{
lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3438_; 
v_isSharedCheck_3438_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3438_ == 0)
{
lean_object* v_unused_3439_; 
v_unused_3439_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3439_);
v___x_3432_ = v_code_3246_;
v_isShared_3433_ = v_isSharedCheck_3438_;
goto v_resetjp_3431_;
}
else
{
lean_dec(v_code_3246_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3438_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
lean_object* v___x_3435_; 
if (v_isShared_3433_ == 0)
{
lean_ctor_set(v___x_3432_, 0, v_fvarId_3429_);
v___x_3435_ = v___x_3432_;
goto v_reusejp_3434_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v_fvarId_3429_);
v___x_3435_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3434_;
}
v_reusejp_3434_:
{
uint8_t v_tag_3436_; 
v_tag_3436_ = 0;
struct lean_results_1 _res = {v___x_3435_, v_tag_3436_};
return _res;
}
}
}
else
{
uint8_t v_tag_3440_; 
lean_dec(v_fvarId_3429_);
v_tag_3440_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3440_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_3246_, 1);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
case 6:
{
lean_object* v_type_3443_; lean_object* v___x_3444_; size_t v___x_3445_; size_t v___x_3446_; uint8_t v___x_3447_; 
v_type_3443_ = lean_ctor_get(v_code_3246_, 0);
lean_inc_ref(v_type_3443_);
v___x_3444_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3244_, v_a_3247_, v_t_3245_, v_type_3443_);
v___x_3445_ = lean_ptr_addr(v_type_3443_);
v___x_3446_ = lean_ptr_addr(v___x_3444_);
v___x_3447_ = lean_usize_dec_eq(v___x_3445_, v___x_3446_);
if (v___x_3447_ == 0)
{
lean_object* v___x_3449_; uint8_t v_isShared_3450_; uint8_t v_isSharedCheck_3455_; 
v_isSharedCheck_3455_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3455_ == 0)
{
lean_object* v_unused_3456_; 
v_unused_3456_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3456_);
v___x_3449_ = v_code_3246_;
v_isShared_3450_ = v_isSharedCheck_3455_;
goto v_resetjp_3448_;
}
else
{
lean_dec(v_code_3246_);
v___x_3449_ = lean_box(0);
v_isShared_3450_ = v_isSharedCheck_3455_;
goto v_resetjp_3448_;
}
v_resetjp_3448_:
{
lean_object* v___x_3452_; 
if (v_isShared_3450_ == 0)
{
lean_ctor_set(v___x_3449_, 0, v___x_3444_);
v___x_3452_ = v___x_3449_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3454_; 
v_reuseFailAlloc_3454_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3454_, 0, v___x_3444_);
v___x_3452_ = v_reuseFailAlloc_3454_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
uint8_t v_tag_3453_; 
v_tag_3453_ = 0;
struct lean_results_1 _res = {v___x_3452_, v_tag_3453_};
return _res;
}
}
}
else
{
uint8_t v_tag_3457_; 
lean_dec_ref(v___x_3444_);
v_tag_3457_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3457_};
return _res;
}
}
case 7:
{
lean_object* v_fvarId_3458_; lean_object* v_i_3459_; lean_object* v_y_3460_; lean_object* v_k_3461_; lean_object* v___x_3462_; 
v_fvarId_3458_ = lean_ctor_get(v_code_3246_, 0);
v_i_3459_ = lean_ctor_get(v_code_3246_, 1);
v_y_3460_ = lean_ctor_get(v_code_3246_, 2);
v_k_3461_ = lean_ctor_get(v_code_3246_, 3);
lean_inc(v_fvarId_3458_);
v___x_3462_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_fvarId_3458_, v_t_3245_);
if (!lean_is_scalar(v___x_3462_))
{
lean_object* v_fvarId_3463_; lean_object* v___x_3464_; lean_object* v___y_3465_; uint8_t v___y_3466_; 
v_fvarId_3463_ = lean_ctor_get(v___x_3462_, 0);
lean_inc(v_fvarId_3463_);
lean_dec_ref_known(v___x_3462_, 1);
lean_inc(v_y_3460_);
v___x_3464_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_3244_, v_a_3247_, v_y_3460_, v_t_3245_);
lean_inc_ref(v_k_3461_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3461_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3465_ = _res.v0;
v___y_3466_ = _res.v1;
}
if (v___y_3466_ == 0)
{
size_t v___x_3467_; size_t v___x_3468_; uint8_t v___x_3469_; 
v___x_3467_ = lean_ptr_addr(v_fvarId_3458_);
v___x_3468_ = lean_ptr_addr(v_fvarId_3463_);
v___x_3469_ = lean_usize_dec_eq(v___x_3467_, v___x_3468_);
if (v___x_3469_ == 0)
{
lean_object* v___x_3471_; uint8_t v_isShared_3472_; uint8_t v_isSharedCheck_3477_; 
lean_inc(v_i_3459_);
v_isSharedCheck_3477_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3477_ == 0)
{
lean_object* v_unused_3478_; lean_object* v_unused_3479_; lean_object* v_unused_3480_; lean_object* v_unused_3481_; 
v_unused_3478_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3478_);
v_unused_3479_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3479_);
v_unused_3480_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3480_);
v_unused_3481_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3481_);
v___x_3471_ = v_code_3246_;
v_isShared_3472_ = v_isSharedCheck_3477_;
goto v_resetjp_3470_;
}
else
{
lean_dec(v_code_3246_);
v___x_3471_ = lean_box(0);
v_isShared_3472_ = v_isSharedCheck_3477_;
goto v_resetjp_3470_;
}
v_resetjp_3470_:
{
lean_object* v___x_3474_; 
if (v_isShared_3472_ == 0)
{
lean_ctor_set(v___x_3471_, 3, v___y_3465_);
lean_ctor_set(v___x_3471_, 2, v___x_3464_);
lean_ctor_set(v___x_3471_, 0, v_fvarId_3463_);
v___x_3474_ = v___x_3471_;
goto v_reusejp_3473_;
}
else
{
lean_object* v_reuseFailAlloc_3476_; 
v_reuseFailAlloc_3476_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3476_, 0, v_fvarId_3463_);
lean_ctor_set(v_reuseFailAlloc_3476_, 1, v_i_3459_);
lean_ctor_set(v_reuseFailAlloc_3476_, 2, v___x_3464_);
lean_ctor_set(v_reuseFailAlloc_3476_, 3, v___y_3465_);
v___x_3474_ = v_reuseFailAlloc_3476_;
goto v_reusejp_3473_;
}
v_reusejp_3473_:
{
uint8_t v_tag_3475_; 
v_tag_3475_ = 0;
struct lean_results_1 _res = {v___x_3474_, v_tag_3475_};
return _res;
}
}
}
else
{
uint8_t v___x_3482_; 
v___x_3482_ = lean_nat_dec_eq(v_i_3459_, v_i_3459_);
if (v___x_3482_ == 0)
{
lean_object* v___x_3484_; uint8_t v_isShared_3485_; uint8_t v_isSharedCheck_3490_; 
lean_inc(v_i_3459_);
v_isSharedCheck_3490_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3490_ == 0)
{
lean_object* v_unused_3491_; lean_object* v_unused_3492_; lean_object* v_unused_3493_; lean_object* v_unused_3494_; 
v_unused_3491_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3491_);
v_unused_3492_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3492_);
v_unused_3493_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3493_);
v_unused_3494_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3494_);
v___x_3484_ = v_code_3246_;
v_isShared_3485_ = v_isSharedCheck_3490_;
goto v_resetjp_3483_;
}
else
{
lean_dec(v_code_3246_);
v___x_3484_ = lean_box(0);
v_isShared_3485_ = v_isSharedCheck_3490_;
goto v_resetjp_3483_;
}
v_resetjp_3483_:
{
lean_object* v___x_3487_; 
if (v_isShared_3485_ == 0)
{
lean_ctor_set(v___x_3484_, 3, v___y_3465_);
lean_ctor_set(v___x_3484_, 2, v___x_3464_);
lean_ctor_set(v___x_3484_, 0, v_fvarId_3463_);
v___x_3487_ = v___x_3484_;
goto v_reusejp_3486_;
}
else
{
lean_object* v_reuseFailAlloc_3489_; 
v_reuseFailAlloc_3489_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3489_, 0, v_fvarId_3463_);
lean_ctor_set(v_reuseFailAlloc_3489_, 1, v_i_3459_);
lean_ctor_set(v_reuseFailAlloc_3489_, 2, v___x_3464_);
lean_ctor_set(v_reuseFailAlloc_3489_, 3, v___y_3465_);
v___x_3487_ = v_reuseFailAlloc_3489_;
goto v_reusejp_3486_;
}
v_reusejp_3486_:
{
uint8_t v_tag_3488_; 
v_tag_3488_ = 0;
struct lean_results_1 _res = {v___x_3487_, v_tag_3488_};
return _res;
}
}
}
else
{
size_t v___x_3495_; size_t v___x_3496_; uint8_t v___x_3497_; 
v___x_3495_ = lean_ptr_addr(v_y_3460_);
v___x_3496_ = lean_ptr_addr(v___x_3464_);
v___x_3497_ = lean_usize_dec_eq(v___x_3495_, v___x_3496_);
if (v___x_3497_ == 0)
{
lean_object* v___x_3499_; uint8_t v_isShared_3500_; uint8_t v_isSharedCheck_3505_; 
lean_inc(v_i_3459_);
v_isSharedCheck_3505_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3505_ == 0)
{
lean_object* v_unused_3506_; lean_object* v_unused_3507_; lean_object* v_unused_3508_; lean_object* v_unused_3509_; 
v_unused_3506_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3506_);
v_unused_3507_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3507_);
v_unused_3508_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3508_);
v_unused_3509_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3509_);
v___x_3499_ = v_code_3246_;
v_isShared_3500_ = v_isSharedCheck_3505_;
goto v_resetjp_3498_;
}
else
{
lean_dec(v_code_3246_);
v___x_3499_ = lean_box(0);
v_isShared_3500_ = v_isSharedCheck_3505_;
goto v_resetjp_3498_;
}
v_resetjp_3498_:
{
lean_object* v___x_3502_; 
if (v_isShared_3500_ == 0)
{
lean_ctor_set(v___x_3499_, 3, v___y_3465_);
lean_ctor_set(v___x_3499_, 2, v___x_3464_);
lean_ctor_set(v___x_3499_, 0, v_fvarId_3463_);
v___x_3502_ = v___x_3499_;
goto v_reusejp_3501_;
}
else
{
lean_object* v_reuseFailAlloc_3504_; 
v_reuseFailAlloc_3504_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3504_, 0, v_fvarId_3463_);
lean_ctor_set(v_reuseFailAlloc_3504_, 1, v_i_3459_);
lean_ctor_set(v_reuseFailAlloc_3504_, 2, v___x_3464_);
lean_ctor_set(v_reuseFailAlloc_3504_, 3, v___y_3465_);
v___x_3502_ = v_reuseFailAlloc_3504_;
goto v_reusejp_3501_;
}
v_reusejp_3501_:
{
uint8_t v_tag_3503_; 
v_tag_3503_ = 0;
struct lean_results_1 _res = {v___x_3502_, v_tag_3503_};
return _res;
}
}
}
else
{
size_t v___x_3510_; size_t v___x_3511_; uint8_t v___x_3512_; 
v___x_3510_ = lean_ptr_addr(v_k_3461_);
v___x_3511_ = lean_ptr_addr(v___y_3465_);
v___x_3512_ = lean_usize_dec_eq(v___x_3510_, v___x_3511_);
if (v___x_3512_ == 0)
{
lean_object* v___x_3514_; uint8_t v_isShared_3515_; uint8_t v_isSharedCheck_3520_; 
lean_inc(v_i_3459_);
v_isSharedCheck_3520_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3520_ == 0)
{
lean_object* v_unused_3521_; lean_object* v_unused_3522_; lean_object* v_unused_3523_; lean_object* v_unused_3524_; 
v_unused_3521_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3521_);
v_unused_3522_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3522_);
v_unused_3523_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3523_);
v_unused_3524_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3524_);
v___x_3514_ = v_code_3246_;
v_isShared_3515_ = v_isSharedCheck_3520_;
goto v_resetjp_3513_;
}
else
{
lean_dec(v_code_3246_);
v___x_3514_ = lean_box(0);
v_isShared_3515_ = v_isSharedCheck_3520_;
goto v_resetjp_3513_;
}
v_resetjp_3513_:
{
lean_object* v___x_3517_; 
if (v_isShared_3515_ == 0)
{
lean_ctor_set(v___x_3514_, 3, v___y_3465_);
lean_ctor_set(v___x_3514_, 2, v___x_3464_);
lean_ctor_set(v___x_3514_, 0, v_fvarId_3463_);
v___x_3517_ = v___x_3514_;
goto v_reusejp_3516_;
}
else
{
lean_object* v_reuseFailAlloc_3519_; 
v_reuseFailAlloc_3519_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3519_, 0, v_fvarId_3463_);
lean_ctor_set(v_reuseFailAlloc_3519_, 1, v_i_3459_);
lean_ctor_set(v_reuseFailAlloc_3519_, 2, v___x_3464_);
lean_ctor_set(v_reuseFailAlloc_3519_, 3, v___y_3465_);
v___x_3517_ = v_reuseFailAlloc_3519_;
goto v_reusejp_3516_;
}
v_reusejp_3516_:
{
uint8_t v_tag_3518_; 
v_tag_3518_ = 0;
struct lean_results_1 _res = {v___x_3517_, v_tag_3518_};
return _res;
}
}
}
else
{
uint8_t v_tag_3525_; 
lean_dec(v___y_3465_);
lean_dec(v___x_3464_);
lean_dec(v_fvarId_3463_);
v_tag_3525_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3525_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_3464_);
lean_dec(v_fvarId_3463_);
lean_dec_ref_known(v_code_3246_, 4);
struct lean_results_1 _res = {v___y_3465_, v___y_3466_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_3246_, 4);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
case 8:
{
lean_object* v_fvarId_3528_; lean_object* v_i_3529_; lean_object* v_y_3530_; lean_object* v_k_3531_; lean_object* v___x_3532_; 
v_fvarId_3528_ = lean_ctor_get(v_code_3246_, 0);
v_i_3529_ = lean_ctor_get(v_code_3246_, 1);
v_y_3530_ = lean_ctor_get(v_code_3246_, 2);
v_k_3531_ = lean_ctor_get(v_code_3246_, 3);
lean_inc(v_fvarId_3528_);
v___x_3532_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_fvarId_3528_, v_t_3245_);
if (!lean_is_scalar(v___x_3532_))
{
lean_object* v_fvarId_3533_; lean_object* v___x_3534_; 
v_fvarId_3533_ = lean_ctor_get(v___x_3532_, 0);
lean_inc(v_fvarId_3533_);
lean_dec_ref_known(v___x_3532_, 1);
lean_inc(v_y_3530_);
v___x_3534_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_y_3530_, v_t_3245_);
if (!lean_is_scalar(v___x_3534_))
{
lean_object* v_fvarId_3535_; lean_object* v___y_3536_; uint8_t v___y_3537_; 
v_fvarId_3535_ = lean_ctor_get(v___x_3534_, 0);
lean_inc(v_fvarId_3535_);
lean_dec_ref_known(v___x_3534_, 1);
lean_inc_ref(v_k_3531_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3531_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3536_ = _res.v0;
v___y_3537_ = _res.v1;
}
if (v___y_3537_ == 0)
{
size_t v___x_3538_; size_t v___x_3539_; uint8_t v___x_3540_; 
v___x_3538_ = lean_ptr_addr(v_fvarId_3528_);
v___x_3539_ = lean_ptr_addr(v_fvarId_3533_);
v___x_3540_ = lean_usize_dec_eq(v___x_3538_, v___x_3539_);
if (v___x_3540_ == 0)
{
lean_object* v___x_3542_; uint8_t v_isShared_3543_; uint8_t v_isSharedCheck_3548_; 
lean_inc(v_i_3529_);
v_isSharedCheck_3548_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3548_ == 0)
{
lean_object* v_unused_3549_; lean_object* v_unused_3550_; lean_object* v_unused_3551_; lean_object* v_unused_3552_; 
v_unused_3549_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3549_);
v_unused_3550_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3550_);
v_unused_3551_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3551_);
v_unused_3552_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3552_);
v___x_3542_ = v_code_3246_;
v_isShared_3543_ = v_isSharedCheck_3548_;
goto v_resetjp_3541_;
}
else
{
lean_dec(v_code_3246_);
v___x_3542_ = lean_box(0);
v_isShared_3543_ = v_isSharedCheck_3548_;
goto v_resetjp_3541_;
}
v_resetjp_3541_:
{
lean_object* v___x_3545_; 
if (v_isShared_3543_ == 0)
{
lean_ctor_set(v___x_3542_, 3, v___y_3536_);
lean_ctor_set(v___x_3542_, 2, v_fvarId_3535_);
lean_ctor_set(v___x_3542_, 0, v_fvarId_3533_);
v___x_3545_ = v___x_3542_;
goto v_reusejp_3544_;
}
else
{
lean_object* v_reuseFailAlloc_3547_; 
v_reuseFailAlloc_3547_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3547_, 0, v_fvarId_3533_);
lean_ctor_set(v_reuseFailAlloc_3547_, 1, v_i_3529_);
lean_ctor_set(v_reuseFailAlloc_3547_, 2, v_fvarId_3535_);
lean_ctor_set(v_reuseFailAlloc_3547_, 3, v___y_3536_);
v___x_3545_ = v_reuseFailAlloc_3547_;
goto v_reusejp_3544_;
}
v_reusejp_3544_:
{
uint8_t v_tag_3546_; 
v_tag_3546_ = 0;
struct lean_results_1 _res = {v___x_3545_, v_tag_3546_};
return _res;
}
}
}
else
{
uint8_t v___x_3553_; 
v___x_3553_ = lean_nat_dec_eq(v_i_3529_, v_i_3529_);
if (v___x_3553_ == 0)
{
lean_object* v___x_3555_; uint8_t v_isShared_3556_; uint8_t v_isSharedCheck_3561_; 
lean_inc(v_i_3529_);
v_isSharedCheck_3561_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3561_ == 0)
{
lean_object* v_unused_3562_; lean_object* v_unused_3563_; lean_object* v_unused_3564_; lean_object* v_unused_3565_; 
v_unused_3562_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3562_);
v_unused_3563_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3563_);
v_unused_3564_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3564_);
v_unused_3565_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3565_);
v___x_3555_ = v_code_3246_;
v_isShared_3556_ = v_isSharedCheck_3561_;
goto v_resetjp_3554_;
}
else
{
lean_dec(v_code_3246_);
v___x_3555_ = lean_box(0);
v_isShared_3556_ = v_isSharedCheck_3561_;
goto v_resetjp_3554_;
}
v_resetjp_3554_:
{
lean_object* v___x_3558_; 
if (v_isShared_3556_ == 0)
{
lean_ctor_set(v___x_3555_, 3, v___y_3536_);
lean_ctor_set(v___x_3555_, 2, v_fvarId_3535_);
lean_ctor_set(v___x_3555_, 0, v_fvarId_3533_);
v___x_3558_ = v___x_3555_;
goto v_reusejp_3557_;
}
else
{
lean_object* v_reuseFailAlloc_3560_; 
v_reuseFailAlloc_3560_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3560_, 0, v_fvarId_3533_);
lean_ctor_set(v_reuseFailAlloc_3560_, 1, v_i_3529_);
lean_ctor_set(v_reuseFailAlloc_3560_, 2, v_fvarId_3535_);
lean_ctor_set(v_reuseFailAlloc_3560_, 3, v___y_3536_);
v___x_3558_ = v_reuseFailAlloc_3560_;
goto v_reusejp_3557_;
}
v_reusejp_3557_:
{
uint8_t v_tag_3559_; 
v_tag_3559_ = 0;
struct lean_results_1 _res = {v___x_3558_, v_tag_3559_};
return _res;
}
}
}
else
{
size_t v___x_3566_; size_t v___x_3567_; uint8_t v___x_3568_; 
v___x_3566_ = lean_ptr_addr(v_y_3530_);
v___x_3567_ = lean_ptr_addr(v_fvarId_3535_);
v___x_3568_ = lean_usize_dec_eq(v___x_3566_, v___x_3567_);
if (v___x_3568_ == 0)
{
lean_object* v___x_3570_; uint8_t v_isShared_3571_; uint8_t v_isSharedCheck_3576_; 
lean_inc(v_i_3529_);
v_isSharedCheck_3576_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3576_ == 0)
{
lean_object* v_unused_3577_; lean_object* v_unused_3578_; lean_object* v_unused_3579_; lean_object* v_unused_3580_; 
v_unused_3577_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3577_);
v_unused_3578_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3578_);
v_unused_3579_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3579_);
v_unused_3580_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3580_);
v___x_3570_ = v_code_3246_;
v_isShared_3571_ = v_isSharedCheck_3576_;
goto v_resetjp_3569_;
}
else
{
lean_dec(v_code_3246_);
v___x_3570_ = lean_box(0);
v_isShared_3571_ = v_isSharedCheck_3576_;
goto v_resetjp_3569_;
}
v_resetjp_3569_:
{
lean_object* v___x_3573_; 
if (v_isShared_3571_ == 0)
{
lean_ctor_set(v___x_3570_, 3, v___y_3536_);
lean_ctor_set(v___x_3570_, 2, v_fvarId_3535_);
lean_ctor_set(v___x_3570_, 0, v_fvarId_3533_);
v___x_3573_ = v___x_3570_;
goto v_reusejp_3572_;
}
else
{
lean_object* v_reuseFailAlloc_3575_; 
v_reuseFailAlloc_3575_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3575_, 0, v_fvarId_3533_);
lean_ctor_set(v_reuseFailAlloc_3575_, 1, v_i_3529_);
lean_ctor_set(v_reuseFailAlloc_3575_, 2, v_fvarId_3535_);
lean_ctor_set(v_reuseFailAlloc_3575_, 3, v___y_3536_);
v___x_3573_ = v_reuseFailAlloc_3575_;
goto v_reusejp_3572_;
}
v_reusejp_3572_:
{
uint8_t v_tag_3574_; 
v_tag_3574_ = 0;
struct lean_results_1 _res = {v___x_3573_, v_tag_3574_};
return _res;
}
}
}
else
{
size_t v___x_3581_; size_t v___x_3582_; uint8_t v___x_3583_; 
v___x_3581_ = lean_ptr_addr(v_k_3531_);
v___x_3582_ = lean_ptr_addr(v___y_3536_);
v___x_3583_ = lean_usize_dec_eq(v___x_3581_, v___x_3582_);
if (v___x_3583_ == 0)
{
lean_object* v___x_3585_; uint8_t v_isShared_3586_; uint8_t v_isSharedCheck_3591_; 
lean_inc(v_i_3529_);
v_isSharedCheck_3591_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3591_ == 0)
{
lean_object* v_unused_3592_; lean_object* v_unused_3593_; lean_object* v_unused_3594_; lean_object* v_unused_3595_; 
v_unused_3592_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3592_);
v_unused_3593_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3593_);
v_unused_3594_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3594_);
v_unused_3595_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3595_);
v___x_3585_ = v_code_3246_;
v_isShared_3586_ = v_isSharedCheck_3591_;
goto v_resetjp_3584_;
}
else
{
lean_dec(v_code_3246_);
v___x_3585_ = lean_box(0);
v_isShared_3586_ = v_isSharedCheck_3591_;
goto v_resetjp_3584_;
}
v_resetjp_3584_:
{
lean_object* v___x_3588_; 
if (v_isShared_3586_ == 0)
{
lean_ctor_set(v___x_3585_, 3, v___y_3536_);
lean_ctor_set(v___x_3585_, 2, v_fvarId_3535_);
lean_ctor_set(v___x_3585_, 0, v_fvarId_3533_);
v___x_3588_ = v___x_3585_;
goto v_reusejp_3587_;
}
else
{
lean_object* v_reuseFailAlloc_3590_; 
v_reuseFailAlloc_3590_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3590_, 0, v_fvarId_3533_);
lean_ctor_set(v_reuseFailAlloc_3590_, 1, v_i_3529_);
lean_ctor_set(v_reuseFailAlloc_3590_, 2, v_fvarId_3535_);
lean_ctor_set(v_reuseFailAlloc_3590_, 3, v___y_3536_);
v___x_3588_ = v_reuseFailAlloc_3590_;
goto v_reusejp_3587_;
}
v_reusejp_3587_:
{
uint8_t v_tag_3589_; 
v_tag_3589_ = 0;
struct lean_results_1 _res = {v___x_3588_, v_tag_3589_};
return _res;
}
}
}
else
{
uint8_t v_tag_3596_; 
lean_dec(v___y_3536_);
lean_dec(v_fvarId_3535_);
lean_dec(v_fvarId_3533_);
v_tag_3596_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3596_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_fvarId_3535_);
lean_dec(v_fvarId_3533_);
lean_dec_ref_known(v_code_3246_, 4);
struct lean_results_1 _res = {v___y_3536_, v___y_3537_};
return _res;
}
}
else
{
lean_dec(v_fvarId_3533_);
lean_dec_ref_known(v_code_3246_, 4);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
else
{
lean_dec_ref_known(v_code_3246_, 4);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
case 9:
{
lean_object* v_fvarId_3601_; lean_object* v_i_3602_; lean_object* v_offset_3603_; lean_object* v_y_3604_; lean_object* v_ty_3605_; lean_object* v_k_3606_; lean_object* v___x_3607_; 
v_fvarId_3601_ = lean_ctor_get(v_code_3246_, 0);
v_i_3602_ = lean_ctor_get(v_code_3246_, 1);
v_offset_3603_ = lean_ctor_get(v_code_3246_, 2);
v_y_3604_ = lean_ctor_get(v_code_3246_, 3);
v_ty_3605_ = lean_ctor_get(v_code_3246_, 4);
v_k_3606_ = lean_ctor_get(v_code_3246_, 5);
lean_inc(v_fvarId_3601_);
v___x_3607_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_fvarId_3601_, v_t_3245_);
if (!lean_is_scalar(v___x_3607_))
{
lean_object* v_fvarId_3608_; lean_object* v___x_3609_; 
v_fvarId_3608_ = lean_ctor_get(v___x_3607_, 0);
lean_inc(v_fvarId_3608_);
lean_dec_ref_known(v___x_3607_, 1);
lean_inc(v_y_3604_);
v___x_3609_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_y_3604_, v_t_3245_);
if (!lean_is_scalar(v___x_3609_))
{
lean_object* v_fvarId_3610_; lean_object* v___x_3611_; lean_object* v___y_3612_; uint8_t v___y_3613_; 
v_fvarId_3610_ = lean_ctor_get(v___x_3609_, 0);
lean_inc(v_fvarId_3610_);
lean_dec_ref_known(v___x_3609_, 1);
lean_inc_ref(v_ty_3605_);
v___x_3611_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3244_, v_a_3247_, v_t_3245_, v_ty_3605_);
lean_inc_ref(v_k_3606_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3606_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3612_ = _res.v0;
v___y_3613_ = _res.v1;
}
if (v___y_3613_ == 0)
{
size_t v___x_3614_; size_t v___x_3615_; uint8_t v___x_3616_; 
v___x_3614_ = lean_ptr_addr(v_fvarId_3601_);
v___x_3615_ = lean_ptr_addr(v_fvarId_3608_);
v___x_3616_ = lean_usize_dec_eq(v___x_3614_, v___x_3615_);
if (v___x_3616_ == 0)
{
lean_object* v___x_3618_; uint8_t v_isShared_3619_; uint8_t v_isSharedCheck_3624_; 
lean_inc(v_offset_3603_);
lean_inc(v_i_3602_);
v_isSharedCheck_3624_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3624_ == 0)
{
lean_object* v_unused_3625_; lean_object* v_unused_3626_; lean_object* v_unused_3627_; lean_object* v_unused_3628_; lean_object* v_unused_3629_; lean_object* v_unused_3630_; 
v_unused_3625_ = lean_ctor_get(v_code_3246_, 5);
lean_dec(v_unused_3625_);
v_unused_3626_ = lean_ctor_get(v_code_3246_, 4);
lean_dec(v_unused_3626_);
v_unused_3627_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3627_);
v_unused_3628_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3628_);
v_unused_3629_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3629_);
v_unused_3630_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3630_);
v___x_3618_ = v_code_3246_;
v_isShared_3619_ = v_isSharedCheck_3624_;
goto v_resetjp_3617_;
}
else
{
lean_dec(v_code_3246_);
v___x_3618_ = lean_box(0);
v_isShared_3619_ = v_isSharedCheck_3624_;
goto v_resetjp_3617_;
}
v_resetjp_3617_:
{
lean_object* v___x_3621_; 
if (v_isShared_3619_ == 0)
{
lean_ctor_set(v___x_3618_, 5, v___y_3612_);
lean_ctor_set(v___x_3618_, 4, v___x_3611_);
lean_ctor_set(v___x_3618_, 3, v_fvarId_3610_);
lean_ctor_set(v___x_3618_, 0, v_fvarId_3608_);
v___x_3621_ = v___x_3618_;
goto v_reusejp_3620_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v_fvarId_3608_);
lean_ctor_set(v_reuseFailAlloc_3623_, 1, v_i_3602_);
lean_ctor_set(v_reuseFailAlloc_3623_, 2, v_offset_3603_);
lean_ctor_set(v_reuseFailAlloc_3623_, 3, v_fvarId_3610_);
lean_ctor_set(v_reuseFailAlloc_3623_, 4, v___x_3611_);
lean_ctor_set(v_reuseFailAlloc_3623_, 5, v___y_3612_);
v___x_3621_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3620_;
}
v_reusejp_3620_:
{
uint8_t v_tag_3622_; 
v_tag_3622_ = 0;
struct lean_results_1 _res = {v___x_3621_, v_tag_3622_};
return _res;
}
}
}
else
{
uint8_t v___x_3631_; 
v___x_3631_ = lean_nat_dec_eq(v_i_3602_, v_i_3602_);
if (v___x_3631_ == 0)
{
lean_object* v___x_3633_; uint8_t v_isShared_3634_; uint8_t v_isSharedCheck_3639_; 
lean_inc(v_offset_3603_);
lean_inc(v_i_3602_);
v_isSharedCheck_3639_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3639_ == 0)
{
lean_object* v_unused_3640_; lean_object* v_unused_3641_; lean_object* v_unused_3642_; lean_object* v_unused_3643_; lean_object* v_unused_3644_; lean_object* v_unused_3645_; 
v_unused_3640_ = lean_ctor_get(v_code_3246_, 5);
lean_dec(v_unused_3640_);
v_unused_3641_ = lean_ctor_get(v_code_3246_, 4);
lean_dec(v_unused_3641_);
v_unused_3642_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3642_);
v_unused_3643_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3643_);
v_unused_3644_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3644_);
v_unused_3645_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3645_);
v___x_3633_ = v_code_3246_;
v_isShared_3634_ = v_isSharedCheck_3639_;
goto v_resetjp_3632_;
}
else
{
lean_dec(v_code_3246_);
v___x_3633_ = lean_box(0);
v_isShared_3634_ = v_isSharedCheck_3639_;
goto v_resetjp_3632_;
}
v_resetjp_3632_:
{
lean_object* v___x_3636_; 
if (v_isShared_3634_ == 0)
{
lean_ctor_set(v___x_3633_, 5, v___y_3612_);
lean_ctor_set(v___x_3633_, 4, v___x_3611_);
lean_ctor_set(v___x_3633_, 3, v_fvarId_3610_);
lean_ctor_set(v___x_3633_, 0, v_fvarId_3608_);
v___x_3636_ = v___x_3633_;
goto v_reusejp_3635_;
}
else
{
lean_object* v_reuseFailAlloc_3638_; 
v_reuseFailAlloc_3638_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3638_, 0, v_fvarId_3608_);
lean_ctor_set(v_reuseFailAlloc_3638_, 1, v_i_3602_);
lean_ctor_set(v_reuseFailAlloc_3638_, 2, v_offset_3603_);
lean_ctor_set(v_reuseFailAlloc_3638_, 3, v_fvarId_3610_);
lean_ctor_set(v_reuseFailAlloc_3638_, 4, v___x_3611_);
lean_ctor_set(v_reuseFailAlloc_3638_, 5, v___y_3612_);
v___x_3636_ = v_reuseFailAlloc_3638_;
goto v_reusejp_3635_;
}
v_reusejp_3635_:
{
uint8_t v_tag_3637_; 
v_tag_3637_ = 0;
struct lean_results_1 _res = {v___x_3636_, v_tag_3637_};
return _res;
}
}
}
else
{
uint8_t v___x_3646_; 
v___x_3646_ = lean_nat_dec_eq(v_offset_3603_, v_offset_3603_);
if (v___x_3646_ == 0)
{
lean_object* v___x_3648_; uint8_t v_isShared_3649_; uint8_t v_isSharedCheck_3654_; 
lean_inc(v_offset_3603_);
lean_inc(v_i_3602_);
v_isSharedCheck_3654_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3654_ == 0)
{
lean_object* v_unused_3655_; lean_object* v_unused_3656_; lean_object* v_unused_3657_; lean_object* v_unused_3658_; lean_object* v_unused_3659_; lean_object* v_unused_3660_; 
v_unused_3655_ = lean_ctor_get(v_code_3246_, 5);
lean_dec(v_unused_3655_);
v_unused_3656_ = lean_ctor_get(v_code_3246_, 4);
lean_dec(v_unused_3656_);
v_unused_3657_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3657_);
v_unused_3658_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3658_);
v_unused_3659_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3659_);
v_unused_3660_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3660_);
v___x_3648_ = v_code_3246_;
v_isShared_3649_ = v_isSharedCheck_3654_;
goto v_resetjp_3647_;
}
else
{
lean_dec(v_code_3246_);
v___x_3648_ = lean_box(0);
v_isShared_3649_ = v_isSharedCheck_3654_;
goto v_resetjp_3647_;
}
v_resetjp_3647_:
{
lean_object* v___x_3651_; 
if (v_isShared_3649_ == 0)
{
lean_ctor_set(v___x_3648_, 5, v___y_3612_);
lean_ctor_set(v___x_3648_, 4, v___x_3611_);
lean_ctor_set(v___x_3648_, 3, v_fvarId_3610_);
lean_ctor_set(v___x_3648_, 0, v_fvarId_3608_);
v___x_3651_ = v___x_3648_;
goto v_reusejp_3650_;
}
else
{
lean_object* v_reuseFailAlloc_3653_; 
v_reuseFailAlloc_3653_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3653_, 0, v_fvarId_3608_);
lean_ctor_set(v_reuseFailAlloc_3653_, 1, v_i_3602_);
lean_ctor_set(v_reuseFailAlloc_3653_, 2, v_offset_3603_);
lean_ctor_set(v_reuseFailAlloc_3653_, 3, v_fvarId_3610_);
lean_ctor_set(v_reuseFailAlloc_3653_, 4, v___x_3611_);
lean_ctor_set(v_reuseFailAlloc_3653_, 5, v___y_3612_);
v___x_3651_ = v_reuseFailAlloc_3653_;
goto v_reusejp_3650_;
}
v_reusejp_3650_:
{
uint8_t v_tag_3652_; 
v_tag_3652_ = 0;
struct lean_results_1 _res = {v___x_3651_, v_tag_3652_};
return _res;
}
}
}
else
{
size_t v___x_3661_; size_t v___x_3662_; uint8_t v___x_3663_; 
v___x_3661_ = lean_ptr_addr(v_y_3604_);
v___x_3662_ = lean_ptr_addr(v_fvarId_3610_);
v___x_3663_ = lean_usize_dec_eq(v___x_3661_, v___x_3662_);
if (v___x_3663_ == 0)
{
lean_object* v___x_3665_; uint8_t v_isShared_3666_; uint8_t v_isSharedCheck_3671_; 
lean_inc(v_offset_3603_);
lean_inc(v_i_3602_);
v_isSharedCheck_3671_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3671_ == 0)
{
lean_object* v_unused_3672_; lean_object* v_unused_3673_; lean_object* v_unused_3674_; lean_object* v_unused_3675_; lean_object* v_unused_3676_; lean_object* v_unused_3677_; 
v_unused_3672_ = lean_ctor_get(v_code_3246_, 5);
lean_dec(v_unused_3672_);
v_unused_3673_ = lean_ctor_get(v_code_3246_, 4);
lean_dec(v_unused_3673_);
v_unused_3674_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3674_);
v_unused_3675_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3675_);
v_unused_3676_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3676_);
v_unused_3677_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3677_);
v___x_3665_ = v_code_3246_;
v_isShared_3666_ = v_isSharedCheck_3671_;
goto v_resetjp_3664_;
}
else
{
lean_dec(v_code_3246_);
v___x_3665_ = lean_box(0);
v_isShared_3666_ = v_isSharedCheck_3671_;
goto v_resetjp_3664_;
}
v_resetjp_3664_:
{
lean_object* v___x_3668_; 
if (v_isShared_3666_ == 0)
{
lean_ctor_set(v___x_3665_, 5, v___y_3612_);
lean_ctor_set(v___x_3665_, 4, v___x_3611_);
lean_ctor_set(v___x_3665_, 3, v_fvarId_3610_);
lean_ctor_set(v___x_3665_, 0, v_fvarId_3608_);
v___x_3668_ = v___x_3665_;
goto v_reusejp_3667_;
}
else
{
lean_object* v_reuseFailAlloc_3670_; 
v_reuseFailAlloc_3670_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3670_, 0, v_fvarId_3608_);
lean_ctor_set(v_reuseFailAlloc_3670_, 1, v_i_3602_);
lean_ctor_set(v_reuseFailAlloc_3670_, 2, v_offset_3603_);
lean_ctor_set(v_reuseFailAlloc_3670_, 3, v_fvarId_3610_);
lean_ctor_set(v_reuseFailAlloc_3670_, 4, v___x_3611_);
lean_ctor_set(v_reuseFailAlloc_3670_, 5, v___y_3612_);
v___x_3668_ = v_reuseFailAlloc_3670_;
goto v_reusejp_3667_;
}
v_reusejp_3667_:
{
uint8_t v_tag_3669_; 
v_tag_3669_ = 0;
struct lean_results_1 _res = {v___x_3668_, v_tag_3669_};
return _res;
}
}
}
else
{
size_t v___x_3678_; size_t v___x_3679_; uint8_t v___x_3680_; 
v___x_3678_ = lean_ptr_addr(v_ty_3605_);
v___x_3679_ = lean_ptr_addr(v___x_3611_);
v___x_3680_ = lean_usize_dec_eq(v___x_3678_, v___x_3679_);
if (v___x_3680_ == 0)
{
lean_object* v___x_3682_; uint8_t v_isShared_3683_; uint8_t v_isSharedCheck_3688_; 
lean_inc(v_offset_3603_);
lean_inc(v_i_3602_);
v_isSharedCheck_3688_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3688_ == 0)
{
lean_object* v_unused_3689_; lean_object* v_unused_3690_; lean_object* v_unused_3691_; lean_object* v_unused_3692_; lean_object* v_unused_3693_; lean_object* v_unused_3694_; 
v_unused_3689_ = lean_ctor_get(v_code_3246_, 5);
lean_dec(v_unused_3689_);
v_unused_3690_ = lean_ctor_get(v_code_3246_, 4);
lean_dec(v_unused_3690_);
v_unused_3691_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3691_);
v_unused_3692_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3692_);
v_unused_3693_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3693_);
v_unused_3694_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3694_);
v___x_3682_ = v_code_3246_;
v_isShared_3683_ = v_isSharedCheck_3688_;
goto v_resetjp_3681_;
}
else
{
lean_dec(v_code_3246_);
v___x_3682_ = lean_box(0);
v_isShared_3683_ = v_isSharedCheck_3688_;
goto v_resetjp_3681_;
}
v_resetjp_3681_:
{
lean_object* v___x_3685_; 
if (v_isShared_3683_ == 0)
{
lean_ctor_set(v___x_3682_, 5, v___y_3612_);
lean_ctor_set(v___x_3682_, 4, v___x_3611_);
lean_ctor_set(v___x_3682_, 3, v_fvarId_3610_);
lean_ctor_set(v___x_3682_, 0, v_fvarId_3608_);
v___x_3685_ = v___x_3682_;
goto v_reusejp_3684_;
}
else
{
lean_object* v_reuseFailAlloc_3687_; 
v_reuseFailAlloc_3687_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3687_, 0, v_fvarId_3608_);
lean_ctor_set(v_reuseFailAlloc_3687_, 1, v_i_3602_);
lean_ctor_set(v_reuseFailAlloc_3687_, 2, v_offset_3603_);
lean_ctor_set(v_reuseFailAlloc_3687_, 3, v_fvarId_3610_);
lean_ctor_set(v_reuseFailAlloc_3687_, 4, v___x_3611_);
lean_ctor_set(v_reuseFailAlloc_3687_, 5, v___y_3612_);
v___x_3685_ = v_reuseFailAlloc_3687_;
goto v_reusejp_3684_;
}
v_reusejp_3684_:
{
uint8_t v_tag_3686_; 
v_tag_3686_ = 0;
struct lean_results_1 _res = {v___x_3685_, v_tag_3686_};
return _res;
}
}
}
else
{
size_t v___x_3695_; size_t v___x_3696_; uint8_t v___x_3697_; 
v___x_3695_ = lean_ptr_addr(v_k_3606_);
v___x_3696_ = lean_ptr_addr(v___y_3612_);
v___x_3697_ = lean_usize_dec_eq(v___x_3695_, v___x_3696_);
if (v___x_3697_ == 0)
{
lean_object* v___x_3699_; uint8_t v_isShared_3700_; uint8_t v_isSharedCheck_3705_; 
lean_inc(v_offset_3603_);
lean_inc(v_i_3602_);
v_isSharedCheck_3705_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3705_ == 0)
{
lean_object* v_unused_3706_; lean_object* v_unused_3707_; lean_object* v_unused_3708_; lean_object* v_unused_3709_; lean_object* v_unused_3710_; lean_object* v_unused_3711_; 
v_unused_3706_ = lean_ctor_get(v_code_3246_, 5);
lean_dec(v_unused_3706_);
v_unused_3707_ = lean_ctor_get(v_code_3246_, 4);
lean_dec(v_unused_3707_);
v_unused_3708_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3708_);
v_unused_3709_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3709_);
v_unused_3710_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3710_);
v_unused_3711_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3711_);
v___x_3699_ = v_code_3246_;
v_isShared_3700_ = v_isSharedCheck_3705_;
goto v_resetjp_3698_;
}
else
{
lean_dec(v_code_3246_);
v___x_3699_ = lean_box(0);
v_isShared_3700_ = v_isSharedCheck_3705_;
goto v_resetjp_3698_;
}
v_resetjp_3698_:
{
lean_object* v___x_3702_; 
if (v_isShared_3700_ == 0)
{
lean_ctor_set(v___x_3699_, 5, v___y_3612_);
lean_ctor_set(v___x_3699_, 4, v___x_3611_);
lean_ctor_set(v___x_3699_, 3, v_fvarId_3610_);
lean_ctor_set(v___x_3699_, 0, v_fvarId_3608_);
v___x_3702_ = v___x_3699_;
goto v_reusejp_3701_;
}
else
{
lean_object* v_reuseFailAlloc_3704_; 
v_reuseFailAlloc_3704_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3704_, 0, v_fvarId_3608_);
lean_ctor_set(v_reuseFailAlloc_3704_, 1, v_i_3602_);
lean_ctor_set(v_reuseFailAlloc_3704_, 2, v_offset_3603_);
lean_ctor_set(v_reuseFailAlloc_3704_, 3, v_fvarId_3610_);
lean_ctor_set(v_reuseFailAlloc_3704_, 4, v___x_3611_);
lean_ctor_set(v_reuseFailAlloc_3704_, 5, v___y_3612_);
v___x_3702_ = v_reuseFailAlloc_3704_;
goto v_reusejp_3701_;
}
v_reusejp_3701_:
{
uint8_t v_tag_3703_; 
v_tag_3703_ = 0;
struct lean_results_1 _res = {v___x_3702_, v_tag_3703_};
return _res;
}
}
}
else
{
uint8_t v_tag_3712_; 
lean_dec(v___y_3612_);
lean_dec_ref(v___x_3611_);
lean_dec(v_fvarId_3610_);
lean_dec(v_fvarId_3608_);
v_tag_3712_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3712_};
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
lean_dec_ref(v___x_3611_);
lean_dec(v_fvarId_3610_);
lean_dec(v_fvarId_3608_);
lean_dec_ref_known(v_code_3246_, 6);
struct lean_results_1 _res = {v___y_3612_, v___y_3613_};
return _res;
}
}
else
{
lean_dec(v_fvarId_3608_);
lean_dec_ref_known(v_code_3246_, 6);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
else
{
lean_dec_ref_known(v_code_3246_, 6);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
case 10:
{
lean_object* v_fvarId_3717_; lean_object* v_cidx_3718_; lean_object* v_k_3719_; lean_object* v___x_3720_; 
v_fvarId_3717_ = lean_ctor_get(v_code_3246_, 0);
v_cidx_3718_ = lean_ctor_get(v_code_3246_, 1);
v_k_3719_ = lean_ctor_get(v_code_3246_, 2);
lean_inc(v_fvarId_3717_);
v___x_3720_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_fvarId_3717_, v_t_3245_);
if (!lean_is_scalar(v___x_3720_))
{
lean_object* v_fvarId_3721_; lean_object* v___y_3722_; uint8_t v___y_3723_; 
v_fvarId_3721_ = lean_ctor_get(v___x_3720_, 0);
lean_inc(v_fvarId_3721_);
lean_dec_ref_known(v___x_3720_, 1);
lean_inc_ref(v_k_3719_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3719_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3722_ = _res.v0;
v___y_3723_ = _res.v1;
}
if (v___y_3723_ == 0)
{
size_t v___x_3724_; size_t v___x_3725_; uint8_t v___x_3726_; 
v___x_3724_ = lean_ptr_addr(v_fvarId_3717_);
v___x_3725_ = lean_ptr_addr(v_fvarId_3721_);
v___x_3726_ = lean_usize_dec_eq(v___x_3724_, v___x_3725_);
if (v___x_3726_ == 0)
{
lean_object* v___x_3728_; uint8_t v_isShared_3729_; uint8_t v_isSharedCheck_3734_; 
lean_inc(v_cidx_3718_);
v_isSharedCheck_3734_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3734_ == 0)
{
lean_object* v_unused_3735_; lean_object* v_unused_3736_; lean_object* v_unused_3737_; 
v_unused_3735_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3735_);
v_unused_3736_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3736_);
v_unused_3737_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3737_);
v___x_3728_ = v_code_3246_;
v_isShared_3729_ = v_isSharedCheck_3734_;
goto v_resetjp_3727_;
}
else
{
lean_dec(v_code_3246_);
v___x_3728_ = lean_box(0);
v_isShared_3729_ = v_isSharedCheck_3734_;
goto v_resetjp_3727_;
}
v_resetjp_3727_:
{
lean_object* v___x_3731_; 
if (v_isShared_3729_ == 0)
{
lean_ctor_set(v___x_3728_, 2, v___y_3722_);
lean_ctor_set(v___x_3728_, 0, v_fvarId_3721_);
v___x_3731_ = v___x_3728_;
goto v_reusejp_3730_;
}
else
{
lean_object* v_reuseFailAlloc_3733_; 
v_reuseFailAlloc_3733_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3733_, 0, v_fvarId_3721_);
lean_ctor_set(v_reuseFailAlloc_3733_, 1, v_cidx_3718_);
lean_ctor_set(v_reuseFailAlloc_3733_, 2, v___y_3722_);
v___x_3731_ = v_reuseFailAlloc_3733_;
goto v_reusejp_3730_;
}
v_reusejp_3730_:
{
uint8_t v_tag_3732_; 
v_tag_3732_ = 0;
struct lean_results_1 _res = {v___x_3731_, v_tag_3732_};
return _res;
}
}
}
else
{
uint8_t v___x_3738_; 
v___x_3738_ = lean_nat_dec_eq(v_cidx_3718_, v_cidx_3718_);
if (v___x_3738_ == 0)
{
lean_object* v___x_3740_; uint8_t v_isShared_3741_; uint8_t v_isSharedCheck_3746_; 
lean_inc(v_cidx_3718_);
v_isSharedCheck_3746_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3746_ == 0)
{
lean_object* v_unused_3747_; lean_object* v_unused_3748_; lean_object* v_unused_3749_; 
v_unused_3747_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3747_);
v_unused_3748_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3748_);
v_unused_3749_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3749_);
v___x_3740_ = v_code_3246_;
v_isShared_3741_ = v_isSharedCheck_3746_;
goto v_resetjp_3739_;
}
else
{
lean_dec(v_code_3246_);
v___x_3740_ = lean_box(0);
v_isShared_3741_ = v_isSharedCheck_3746_;
goto v_resetjp_3739_;
}
v_resetjp_3739_:
{
lean_object* v___x_3743_; 
if (v_isShared_3741_ == 0)
{
lean_ctor_set(v___x_3740_, 2, v___y_3722_);
lean_ctor_set(v___x_3740_, 0, v_fvarId_3721_);
v___x_3743_ = v___x_3740_;
goto v_reusejp_3742_;
}
else
{
lean_object* v_reuseFailAlloc_3745_; 
v_reuseFailAlloc_3745_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3745_, 0, v_fvarId_3721_);
lean_ctor_set(v_reuseFailAlloc_3745_, 1, v_cidx_3718_);
lean_ctor_set(v_reuseFailAlloc_3745_, 2, v___y_3722_);
v___x_3743_ = v_reuseFailAlloc_3745_;
goto v_reusejp_3742_;
}
v_reusejp_3742_:
{
uint8_t v_tag_3744_; 
v_tag_3744_ = 0;
struct lean_results_1 _res = {v___x_3743_, v_tag_3744_};
return _res;
}
}
}
else
{
size_t v___x_3750_; size_t v___x_3751_; uint8_t v___x_3752_; 
v___x_3750_ = lean_ptr_addr(v_k_3719_);
v___x_3751_ = lean_ptr_addr(v___y_3722_);
v___x_3752_ = lean_usize_dec_eq(v___x_3750_, v___x_3751_);
if (v___x_3752_ == 0)
{
lean_object* v___x_3754_; uint8_t v_isShared_3755_; uint8_t v_isSharedCheck_3760_; 
lean_inc(v_cidx_3718_);
v_isSharedCheck_3760_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3760_ == 0)
{
lean_object* v_unused_3761_; lean_object* v_unused_3762_; lean_object* v_unused_3763_; 
v_unused_3761_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3761_);
v_unused_3762_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3762_);
v_unused_3763_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3763_);
v___x_3754_ = v_code_3246_;
v_isShared_3755_ = v_isSharedCheck_3760_;
goto v_resetjp_3753_;
}
else
{
lean_dec(v_code_3246_);
v___x_3754_ = lean_box(0);
v_isShared_3755_ = v_isSharedCheck_3760_;
goto v_resetjp_3753_;
}
v_resetjp_3753_:
{
lean_object* v___x_3757_; 
if (v_isShared_3755_ == 0)
{
lean_ctor_set(v___x_3754_, 2, v___y_3722_);
lean_ctor_set(v___x_3754_, 0, v_fvarId_3721_);
v___x_3757_ = v___x_3754_;
goto v_reusejp_3756_;
}
else
{
lean_object* v_reuseFailAlloc_3759_; 
v_reuseFailAlloc_3759_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3759_, 0, v_fvarId_3721_);
lean_ctor_set(v_reuseFailAlloc_3759_, 1, v_cidx_3718_);
lean_ctor_set(v_reuseFailAlloc_3759_, 2, v___y_3722_);
v___x_3757_ = v_reuseFailAlloc_3759_;
goto v_reusejp_3756_;
}
v_reusejp_3756_:
{
uint8_t v_tag_3758_; 
v_tag_3758_ = 0;
struct lean_results_1 _res = {v___x_3757_, v_tag_3758_};
return _res;
}
}
}
else
{
uint8_t v_tag_3764_; 
lean_dec(v___y_3722_);
lean_dec(v_fvarId_3721_);
v_tag_3764_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3764_};
return _res;
}
}
}
}
else
{
lean_dec(v_fvarId_3721_);
lean_dec_ref_known(v_code_3246_, 3);
struct lean_results_1 _res = {v___y_3722_, v___y_3723_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_3246_, 3);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
case 11:
{
lean_object* v_fvarId_3767_; lean_object* v_n_3768_; uint8_t v_check_3769_; uint8_t v_persistent_3770_; lean_object* v_k_3771_; lean_object* v___x_3772_; 
v_fvarId_3767_ = lean_ctor_get(v_code_3246_, 0);
v_n_3768_ = lean_ctor_get(v_code_3246_, 1);
v_check_3769_ = lean_ctor_get_uint8(v_code_3246_, sizeof(void*)*3);
v_persistent_3770_ = lean_ctor_get_uint8(v_code_3246_, sizeof(void*)*3 + 1);
v_k_3771_ = lean_ctor_get(v_code_3246_, 2);
lean_inc(v_fvarId_3767_);
v___x_3772_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_fvarId_3767_, v_t_3245_);
if (!lean_is_scalar(v___x_3772_))
{
lean_object* v_fvarId_3773_; lean_object* v___y_3774_; uint8_t v___y_3775_; 
v_fvarId_3773_ = lean_ctor_get(v___x_3772_, 0);
lean_inc(v_fvarId_3773_);
lean_dec_ref_known(v___x_3772_, 1);
lean_inc_ref(v_k_3771_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3771_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3774_ = _res.v0;
v___y_3775_ = _res.v1;
}
if (v___y_3775_ == 0)
{
size_t v___x_3776_; size_t v___x_3777_; uint8_t v___x_3778_; 
v___x_3776_ = lean_ptr_addr(v_fvarId_3767_);
v___x_3777_ = lean_ptr_addr(v_fvarId_3773_);
v___x_3778_ = lean_usize_dec_eq(v___x_3776_, v___x_3777_);
if (v___x_3778_ == 0)
{
lean_object* v___x_3780_; uint8_t v_isShared_3781_; uint8_t v_isSharedCheck_3786_; 
lean_inc(v_n_3768_);
v_isSharedCheck_3786_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3786_ == 0)
{
lean_object* v_unused_3787_; lean_object* v_unused_3788_; lean_object* v_unused_3789_; 
v_unused_3787_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3787_);
v_unused_3788_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3788_);
v_unused_3789_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3789_);
v___x_3780_ = v_code_3246_;
v_isShared_3781_ = v_isSharedCheck_3786_;
goto v_resetjp_3779_;
}
else
{
lean_dec(v_code_3246_);
v___x_3780_ = lean_box(0);
v_isShared_3781_ = v_isSharedCheck_3786_;
goto v_resetjp_3779_;
}
v_resetjp_3779_:
{
lean_object* v___x_3783_; 
if (v_isShared_3781_ == 0)
{
lean_ctor_set(v___x_3780_, 2, v___y_3774_);
lean_ctor_set(v___x_3780_, 0, v_fvarId_3773_);
v___x_3783_ = v___x_3780_;
goto v_reusejp_3782_;
}
else
{
lean_object* v_reuseFailAlloc_3785_; 
v_reuseFailAlloc_3785_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_3785_, 0, v_fvarId_3773_);
lean_ctor_set(v_reuseFailAlloc_3785_, 1, v_n_3768_);
lean_ctor_set(v_reuseFailAlloc_3785_, 2, v___y_3774_);
lean_ctor_set_uint8(v_reuseFailAlloc_3785_, sizeof(void*)*3, v_check_3769_);
lean_ctor_set_uint8(v_reuseFailAlloc_3785_, sizeof(void*)*3 + 1, v_persistent_3770_);
v___x_3783_ = v_reuseFailAlloc_3785_;
goto v_reusejp_3782_;
}
v_reusejp_3782_:
{
uint8_t v_tag_3784_; 
v_tag_3784_ = 0;
struct lean_results_1 _res = {v___x_3783_, v_tag_3784_};
return _res;
}
}
}
else
{
uint8_t v___x_3790_; 
v___x_3790_ = lean_nat_dec_eq(v_n_3768_, v_n_3768_);
if (v___x_3790_ == 0)
{
lean_object* v___x_3792_; uint8_t v_isShared_3793_; uint8_t v_isSharedCheck_3798_; 
lean_inc(v_n_3768_);
v_isSharedCheck_3798_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3798_ == 0)
{
lean_object* v_unused_3799_; lean_object* v_unused_3800_; lean_object* v_unused_3801_; 
v_unused_3799_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3799_);
v_unused_3800_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3800_);
v_unused_3801_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3801_);
v___x_3792_ = v_code_3246_;
v_isShared_3793_ = v_isSharedCheck_3798_;
goto v_resetjp_3791_;
}
else
{
lean_dec(v_code_3246_);
v___x_3792_ = lean_box(0);
v_isShared_3793_ = v_isSharedCheck_3798_;
goto v_resetjp_3791_;
}
v_resetjp_3791_:
{
lean_object* v___x_3795_; 
if (v_isShared_3793_ == 0)
{
lean_ctor_set(v___x_3792_, 2, v___y_3774_);
lean_ctor_set(v___x_3792_, 0, v_fvarId_3773_);
v___x_3795_ = v___x_3792_;
goto v_reusejp_3794_;
}
else
{
lean_object* v_reuseFailAlloc_3797_; 
v_reuseFailAlloc_3797_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_3797_, 0, v_fvarId_3773_);
lean_ctor_set(v_reuseFailAlloc_3797_, 1, v_n_3768_);
lean_ctor_set(v_reuseFailAlloc_3797_, 2, v___y_3774_);
lean_ctor_set_uint8(v_reuseFailAlloc_3797_, sizeof(void*)*3, v_check_3769_);
lean_ctor_set_uint8(v_reuseFailAlloc_3797_, sizeof(void*)*3 + 1, v_persistent_3770_);
v___x_3795_ = v_reuseFailAlloc_3797_;
goto v_reusejp_3794_;
}
v_reusejp_3794_:
{
uint8_t v_tag_3796_; 
v_tag_3796_ = 0;
struct lean_results_1 _res = {v___x_3795_, v_tag_3796_};
return _res;
}
}
}
else
{
size_t v___x_3802_; size_t v___x_3803_; uint8_t v___x_3804_; 
v___x_3802_ = lean_ptr_addr(v_k_3771_);
v___x_3803_ = lean_ptr_addr(v___y_3774_);
v___x_3804_ = lean_usize_dec_eq(v___x_3802_, v___x_3803_);
if (v___x_3804_ == 0)
{
lean_object* v___x_3806_; uint8_t v_isShared_3807_; uint8_t v_isSharedCheck_3812_; 
lean_inc(v_n_3768_);
v_isSharedCheck_3812_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3812_ == 0)
{
lean_object* v_unused_3813_; lean_object* v_unused_3814_; lean_object* v_unused_3815_; 
v_unused_3813_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3813_);
v_unused_3814_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3814_);
v_unused_3815_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3815_);
v___x_3806_ = v_code_3246_;
v_isShared_3807_ = v_isSharedCheck_3812_;
goto v_resetjp_3805_;
}
else
{
lean_dec(v_code_3246_);
v___x_3806_ = lean_box(0);
v_isShared_3807_ = v_isSharedCheck_3812_;
goto v_resetjp_3805_;
}
v_resetjp_3805_:
{
lean_object* v___x_3809_; 
if (v_isShared_3807_ == 0)
{
lean_ctor_set(v___x_3806_, 2, v___y_3774_);
lean_ctor_set(v___x_3806_, 0, v_fvarId_3773_);
v___x_3809_ = v___x_3806_;
goto v_reusejp_3808_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v_fvarId_3773_);
lean_ctor_set(v_reuseFailAlloc_3811_, 1, v_n_3768_);
lean_ctor_set(v_reuseFailAlloc_3811_, 2, v___y_3774_);
lean_ctor_set_uint8(v_reuseFailAlloc_3811_, sizeof(void*)*3, v_check_3769_);
lean_ctor_set_uint8(v_reuseFailAlloc_3811_, sizeof(void*)*3 + 1, v_persistent_3770_);
v___x_3809_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3808_;
}
v_reusejp_3808_:
{
uint8_t v_tag_3810_; 
v_tag_3810_ = 0;
struct lean_results_1 _res = {v___x_3809_, v_tag_3810_};
return _res;
}
}
}
else
{
uint8_t v_tag_3816_; 
lean_dec(v___y_3774_);
lean_dec(v_fvarId_3773_);
v_tag_3816_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3816_};
return _res;
}
}
}
}
else
{
lean_dec(v_fvarId_3773_);
lean_dec_ref_known(v_code_3246_, 3);
struct lean_results_1 _res = {v___y_3774_, v___y_3775_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_3246_, 3);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
case 12:
{
lean_object* v_fvarId_3819_; lean_object* v_n_3820_; uint8_t v_check_3821_; uint8_t v_persistent_3822_; lean_object* v_objs_x3f_3823_; lean_object* v_k_3824_; lean_object* v___x_3825_; 
v_fvarId_3819_ = lean_ctor_get(v_code_3246_, 0);
v_n_3820_ = lean_ctor_get(v_code_3246_, 1);
v_check_3821_ = lean_ctor_get_uint8(v_code_3246_, sizeof(void*)*4);
v_persistent_3822_ = lean_ctor_get_uint8(v_code_3246_, sizeof(void*)*4 + 1);
v_objs_x3f_3823_ = lean_ctor_get(v_code_3246_, 2);
v_k_3824_ = lean_ctor_get(v_code_3246_, 3);
lean_inc(v_fvarId_3819_);
v___x_3825_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_fvarId_3819_, v_t_3245_);
if (!lean_is_scalar(v___x_3825_))
{
lean_object* v_fvarId_3826_; lean_object* v___y_3827_; uint8_t v___y_3828_; 
v_fvarId_3826_ = lean_ctor_get(v___x_3825_, 0);
lean_inc(v_fvarId_3826_);
lean_dec_ref_known(v___x_3825_, 1);
lean_inc_ref(v_k_3824_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3824_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3827_ = _res.v0;
v___y_3828_ = _res.v1;
}
if (v___y_3828_ == 0)
{
size_t v___x_3829_; size_t v___x_3830_; uint8_t v___x_3831_; 
v___x_3829_ = lean_ptr_addr(v_fvarId_3819_);
v___x_3830_ = lean_ptr_addr(v_fvarId_3826_);
v___x_3831_ = lean_usize_dec_eq(v___x_3829_, v___x_3830_);
if (v___x_3831_ == 0)
{
lean_object* v___x_3833_; uint8_t v_isShared_3834_; uint8_t v_isSharedCheck_3839_; 
lean_inc(v_objs_x3f_3823_);
lean_inc(v_n_3820_);
v_isSharedCheck_3839_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3839_ == 0)
{
lean_object* v_unused_3840_; lean_object* v_unused_3841_; lean_object* v_unused_3842_; lean_object* v_unused_3843_; 
v_unused_3840_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3840_);
v_unused_3841_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3841_);
v_unused_3842_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3842_);
v_unused_3843_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3843_);
v___x_3833_ = v_code_3246_;
v_isShared_3834_ = v_isSharedCheck_3839_;
goto v_resetjp_3832_;
}
else
{
lean_dec(v_code_3246_);
v___x_3833_ = lean_box(0);
v_isShared_3834_ = v_isSharedCheck_3839_;
goto v_resetjp_3832_;
}
v_resetjp_3832_:
{
lean_object* v___x_3836_; 
if (v_isShared_3834_ == 0)
{
lean_ctor_set(v___x_3833_, 3, v___y_3827_);
lean_ctor_set(v___x_3833_, 0, v_fvarId_3826_);
v___x_3836_ = v___x_3833_;
goto v_reusejp_3835_;
}
else
{
lean_object* v_reuseFailAlloc_3838_; 
v_reuseFailAlloc_3838_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3838_, 0, v_fvarId_3826_);
lean_ctor_set(v_reuseFailAlloc_3838_, 1, v_n_3820_);
lean_ctor_set(v_reuseFailAlloc_3838_, 2, v_objs_x3f_3823_);
lean_ctor_set(v_reuseFailAlloc_3838_, 3, v___y_3827_);
lean_ctor_set_uint8(v_reuseFailAlloc_3838_, sizeof(void*)*4, v_check_3821_);
lean_ctor_set_uint8(v_reuseFailAlloc_3838_, sizeof(void*)*4 + 1, v_persistent_3822_);
v___x_3836_ = v_reuseFailAlloc_3838_;
goto v_reusejp_3835_;
}
v_reusejp_3835_:
{
uint8_t v_tag_3837_; 
v_tag_3837_ = 0;
struct lean_results_1 _res = {v___x_3836_, v_tag_3837_};
return _res;
}
}
}
else
{
uint8_t v___x_3844_; 
v___x_3844_ = lean_nat_dec_eq(v_n_3820_, v_n_3820_);
if (v___x_3844_ == 0)
{
lean_object* v___x_3846_; uint8_t v_isShared_3847_; uint8_t v_isSharedCheck_3852_; 
lean_inc(v_objs_x3f_3823_);
lean_inc(v_n_3820_);
v_isSharedCheck_3852_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3852_ == 0)
{
lean_object* v_unused_3853_; lean_object* v_unused_3854_; lean_object* v_unused_3855_; lean_object* v_unused_3856_; 
v_unused_3853_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3853_);
v_unused_3854_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3854_);
v_unused_3855_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3855_);
v_unused_3856_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3856_);
v___x_3846_ = v_code_3246_;
v_isShared_3847_ = v_isSharedCheck_3852_;
goto v_resetjp_3845_;
}
else
{
lean_dec(v_code_3246_);
v___x_3846_ = lean_box(0);
v_isShared_3847_ = v_isSharedCheck_3852_;
goto v_resetjp_3845_;
}
v_resetjp_3845_:
{
lean_object* v___x_3849_; 
if (v_isShared_3847_ == 0)
{
lean_ctor_set(v___x_3846_, 3, v___y_3827_);
lean_ctor_set(v___x_3846_, 0, v_fvarId_3826_);
v___x_3849_ = v___x_3846_;
goto v_reusejp_3848_;
}
else
{
lean_object* v_reuseFailAlloc_3851_; 
v_reuseFailAlloc_3851_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3851_, 0, v_fvarId_3826_);
lean_ctor_set(v_reuseFailAlloc_3851_, 1, v_n_3820_);
lean_ctor_set(v_reuseFailAlloc_3851_, 2, v_objs_x3f_3823_);
lean_ctor_set(v_reuseFailAlloc_3851_, 3, v___y_3827_);
lean_ctor_set_uint8(v_reuseFailAlloc_3851_, sizeof(void*)*4, v_check_3821_);
lean_ctor_set_uint8(v_reuseFailAlloc_3851_, sizeof(void*)*4 + 1, v_persistent_3822_);
v___x_3849_ = v_reuseFailAlloc_3851_;
goto v_reusejp_3848_;
}
v_reusejp_3848_:
{
uint8_t v_tag_3850_; 
v_tag_3850_ = 0;
struct lean_results_1 _res = {v___x_3849_, v_tag_3850_};
return _res;
}
}
}
else
{
size_t v___x_3857_; size_t v___x_3858_; uint8_t v___x_3859_; 
v___x_3857_ = lean_ptr_addr(v_objs_x3f_3823_);
v___x_3858_ = lean_ptr_addr(v_objs_x3f_3823_);
v___x_3859_ = lean_usize_dec_eq(v___x_3857_, v___x_3858_);
if (v___x_3859_ == 0)
{
lean_object* v___x_3861_; uint8_t v_isShared_3862_; uint8_t v_isSharedCheck_3867_; 
lean_inc(v_objs_x3f_3823_);
lean_inc(v_n_3820_);
v_isSharedCheck_3867_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3867_ == 0)
{
lean_object* v_unused_3868_; lean_object* v_unused_3869_; lean_object* v_unused_3870_; lean_object* v_unused_3871_; 
v_unused_3868_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3868_);
v_unused_3869_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3869_);
v_unused_3870_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3870_);
v_unused_3871_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3871_);
v___x_3861_ = v_code_3246_;
v_isShared_3862_ = v_isSharedCheck_3867_;
goto v_resetjp_3860_;
}
else
{
lean_dec(v_code_3246_);
v___x_3861_ = lean_box(0);
v_isShared_3862_ = v_isSharedCheck_3867_;
goto v_resetjp_3860_;
}
v_resetjp_3860_:
{
lean_object* v___x_3864_; 
if (v_isShared_3862_ == 0)
{
lean_ctor_set(v___x_3861_, 3, v___y_3827_);
lean_ctor_set(v___x_3861_, 0, v_fvarId_3826_);
v___x_3864_ = v___x_3861_;
goto v_reusejp_3863_;
}
else
{
lean_object* v_reuseFailAlloc_3866_; 
v_reuseFailAlloc_3866_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3866_, 0, v_fvarId_3826_);
lean_ctor_set(v_reuseFailAlloc_3866_, 1, v_n_3820_);
lean_ctor_set(v_reuseFailAlloc_3866_, 2, v_objs_x3f_3823_);
lean_ctor_set(v_reuseFailAlloc_3866_, 3, v___y_3827_);
lean_ctor_set_uint8(v_reuseFailAlloc_3866_, sizeof(void*)*4, v_check_3821_);
lean_ctor_set_uint8(v_reuseFailAlloc_3866_, sizeof(void*)*4 + 1, v_persistent_3822_);
v___x_3864_ = v_reuseFailAlloc_3866_;
goto v_reusejp_3863_;
}
v_reusejp_3863_:
{
uint8_t v_tag_3865_; 
v_tag_3865_ = 0;
struct lean_results_1 _res = {v___x_3864_, v_tag_3865_};
return _res;
}
}
}
else
{
size_t v___x_3872_; size_t v___x_3873_; uint8_t v___x_3874_; 
v___x_3872_ = lean_ptr_addr(v_k_3824_);
v___x_3873_ = lean_ptr_addr(v___y_3827_);
v___x_3874_ = lean_usize_dec_eq(v___x_3872_, v___x_3873_);
if (v___x_3874_ == 0)
{
lean_object* v___x_3876_; uint8_t v_isShared_3877_; uint8_t v_isSharedCheck_3882_; 
lean_inc(v_objs_x3f_3823_);
lean_inc(v_n_3820_);
v_isSharedCheck_3882_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3882_ == 0)
{
lean_object* v_unused_3883_; lean_object* v_unused_3884_; lean_object* v_unused_3885_; lean_object* v_unused_3886_; 
v_unused_3883_ = lean_ctor_get(v_code_3246_, 3);
lean_dec(v_unused_3883_);
v_unused_3884_ = lean_ctor_get(v_code_3246_, 2);
lean_dec(v_unused_3884_);
v_unused_3885_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3885_);
v_unused_3886_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3886_);
v___x_3876_ = v_code_3246_;
v_isShared_3877_ = v_isSharedCheck_3882_;
goto v_resetjp_3875_;
}
else
{
lean_dec(v_code_3246_);
v___x_3876_ = lean_box(0);
v_isShared_3877_ = v_isSharedCheck_3882_;
goto v_resetjp_3875_;
}
v_resetjp_3875_:
{
lean_object* v___x_3879_; 
if (v_isShared_3877_ == 0)
{
lean_ctor_set(v___x_3876_, 3, v___y_3827_);
lean_ctor_set(v___x_3876_, 0, v_fvarId_3826_);
v___x_3879_ = v___x_3876_;
goto v_reusejp_3878_;
}
else
{
lean_object* v_reuseFailAlloc_3881_; 
v_reuseFailAlloc_3881_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3881_, 0, v_fvarId_3826_);
lean_ctor_set(v_reuseFailAlloc_3881_, 1, v_n_3820_);
lean_ctor_set(v_reuseFailAlloc_3881_, 2, v_objs_x3f_3823_);
lean_ctor_set(v_reuseFailAlloc_3881_, 3, v___y_3827_);
lean_ctor_set_uint8(v_reuseFailAlloc_3881_, sizeof(void*)*4, v_check_3821_);
lean_ctor_set_uint8(v_reuseFailAlloc_3881_, sizeof(void*)*4 + 1, v_persistent_3822_);
v___x_3879_ = v_reuseFailAlloc_3881_;
goto v_reusejp_3878_;
}
v_reusejp_3878_:
{
uint8_t v_tag_3880_; 
v_tag_3880_ = 0;
struct lean_results_1 _res = {v___x_3879_, v_tag_3880_};
return _res;
}
}
}
else
{
uint8_t v_tag_3887_; 
lean_dec(v___y_3827_);
lean_dec(v_fvarId_3826_);
v_tag_3887_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3887_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_fvarId_3826_);
lean_dec_ref_known(v_code_3246_, 4);
struct lean_results_1 _res = {v___y_3827_, v___y_3828_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_3246_, 4);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
case 13:
{
lean_object* v_fvarId_3890_; lean_object* v_k_3891_; lean_object* v___x_3892_; 
v_fvarId_3890_ = lean_ctor_get(v_code_3246_, 0);
v_k_3891_ = lean_ctor_get(v_code_3246_, 1);
lean_inc(v_fvarId_3890_);
v___x_3892_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3247_, v_fvarId_3890_, v_t_3245_);
if (!lean_is_scalar(v___x_3892_))
{
lean_object* v_fvarId_3893_; lean_object* v___y_3894_; uint8_t v___y_3895_; 
v_fvarId_3893_ = lean_ctor_get(v___x_3892_, 0);
lean_inc(v_fvarId_3893_);
lean_dec_ref_known(v___x_3892_, 1);
lean_inc_ref(v_k_3891_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3891_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3894_ = _res.v0;
v___y_3895_ = _res.v1;
}
if (v___y_3895_ == 0)
{
size_t v___x_3896_; size_t v___x_3897_; uint8_t v___x_3898_; 
v___x_3896_ = lean_ptr_addr(v_fvarId_3890_);
v___x_3897_ = lean_ptr_addr(v_fvarId_3893_);
v___x_3898_ = lean_usize_dec_eq(v___x_3896_, v___x_3897_);
if (v___x_3898_ == 0)
{
lean_object* v___x_3900_; uint8_t v_isShared_3901_; uint8_t v_isSharedCheck_3906_; 
v_isSharedCheck_3906_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3906_ == 0)
{
lean_object* v_unused_3907_; lean_object* v_unused_3908_; 
v_unused_3907_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3907_);
v_unused_3908_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3908_);
v___x_3900_ = v_code_3246_;
v_isShared_3901_ = v_isSharedCheck_3906_;
goto v_resetjp_3899_;
}
else
{
lean_dec(v_code_3246_);
v___x_3900_ = lean_box(0);
v_isShared_3901_ = v_isSharedCheck_3906_;
goto v_resetjp_3899_;
}
v_resetjp_3899_:
{
lean_object* v___x_3903_; 
if (v_isShared_3901_ == 0)
{
lean_ctor_set(v___x_3900_, 1, v___y_3894_);
lean_ctor_set(v___x_3900_, 0, v_fvarId_3893_);
v___x_3903_ = v___x_3900_;
goto v_reusejp_3902_;
}
else
{
lean_object* v_reuseFailAlloc_3905_; 
v_reuseFailAlloc_3905_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3905_, 0, v_fvarId_3893_);
lean_ctor_set(v_reuseFailAlloc_3905_, 1, v___y_3894_);
v___x_3903_ = v_reuseFailAlloc_3905_;
goto v_reusejp_3902_;
}
v_reusejp_3902_:
{
uint8_t v_tag_3904_; 
v_tag_3904_ = 0;
struct lean_results_1 _res = {v___x_3903_, v_tag_3904_};
return _res;
}
}
}
else
{
size_t v___x_3909_; size_t v___x_3910_; uint8_t v___x_3911_; 
v___x_3909_ = lean_ptr_addr(v_k_3891_);
v___x_3910_ = lean_ptr_addr(v___y_3894_);
v___x_3911_ = lean_usize_dec_eq(v___x_3909_, v___x_3910_);
if (v___x_3911_ == 0)
{
lean_object* v___x_3913_; uint8_t v_isShared_3914_; uint8_t v_isSharedCheck_3919_; 
v_isSharedCheck_3919_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3919_ == 0)
{
lean_object* v_unused_3920_; lean_object* v_unused_3921_; 
v_unused_3920_ = lean_ctor_get(v_code_3246_, 1);
lean_dec(v_unused_3920_);
v_unused_3921_ = lean_ctor_get(v_code_3246_, 0);
lean_dec(v_unused_3921_);
v___x_3913_ = v_code_3246_;
v_isShared_3914_ = v_isSharedCheck_3919_;
goto v_resetjp_3912_;
}
else
{
lean_dec(v_code_3246_);
v___x_3913_ = lean_box(0);
v_isShared_3914_ = v_isSharedCheck_3919_;
goto v_resetjp_3912_;
}
v_resetjp_3912_:
{
lean_object* v___x_3916_; 
if (v_isShared_3914_ == 0)
{
lean_ctor_set(v___x_3913_, 1, v___y_3894_);
lean_ctor_set(v___x_3913_, 0, v_fvarId_3893_);
v___x_3916_ = v___x_3913_;
goto v_reusejp_3915_;
}
else
{
lean_object* v_reuseFailAlloc_3918_; 
v_reuseFailAlloc_3918_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3918_, 0, v_fvarId_3893_);
lean_ctor_set(v_reuseFailAlloc_3918_, 1, v___y_3894_);
v___x_3916_ = v_reuseFailAlloc_3918_;
goto v_reusejp_3915_;
}
v_reusejp_3915_:
{
uint8_t v_tag_3917_; 
v_tag_3917_ = 0;
struct lean_results_1 _res = {v___x_3916_, v_tag_3917_};
return _res;
}
}
}
else
{
uint8_t v_tag_3922_; 
lean_dec(v___y_3894_);
lean_dec(v_fvarId_3893_);
v_tag_3922_ = 0;
struct lean_results_1 _res = {v_code_3246_, v_tag_3922_};
return _res;
}
}
}
else
{
lean_dec(v_fvarId_3893_);
lean_dec_ref_known(v_code_3246_, 2);
struct lean_results_1 _res = {v___y_3894_, v___y_3895_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_3246_, 2);
return l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3244_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
}
}
case 14:
{
lean_object* v_results_3925_; lean_object* v_fn_3926_; lean_object* v_args_3927_; lean_object* v_k_3928_; lean_object* v___x_3930_; uint8_t v_isShared_3931_; uint8_t v_isSharedCheck_3944_; 
v_results_3925_ = lean_ctor_get(v_code_3246_, 0);
v_fn_3926_ = lean_ctor_get(v_code_3246_, 1);
v_args_3927_ = lean_ctor_get(v_code_3246_, 2);
v_k_3928_ = lean_ctor_get(v_code_3246_, 3);
v_isSharedCheck_3944_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3944_ == 0)
{
v___x_3930_ = v_code_3246_;
v_isShared_3931_ = v_isSharedCheck_3944_;
goto v_resetjp_3929_;
}
else
{
lean_inc(v_k_3928_);
lean_inc(v_args_3927_);
lean_inc(v_fn_3926_);
lean_inc(v_results_3925_);
lean_dec(v_code_3246_);
v___x_3930_ = lean_box(0);
v_isShared_3931_ = v_isSharedCheck_3944_;
goto v_resetjp_3929_;
}
v_resetjp_3929_:
{
lean_object* v___y_3932_; uint8_t v___y_3933_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_3244_, v_t_3245_, v_results_3925_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3932_ = _res.v0;
v___y_3933_ = _res.v1;
}
if (v___y_3933_ == 0)
{
lean_object* v___y_3934_; uint8_t v___y_3935_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_3244_, v_t_3245_, v_args_3927_, v_a_3247_);
v___y_3934_ = _res.v0;
v___y_3935_ = _res.v1;
}
if (v___y_3935_ == 0)
{
lean_object* v___y_3936_; uint8_t v___y_3937_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3244_, v_t_3245_, v_k_3928_, v_a_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_);
v___y_3936_ = _res.v0;
v___y_3937_ = _res.v1;
}
if (v___y_3937_ == 0)
{
lean_object* v___x_3939_; 
if (v_isShared_3931_ == 0)
{
lean_ctor_set(v___x_3930_, 3, v___y_3936_);
lean_ctor_set(v___x_3930_, 2, v___y_3934_);
lean_ctor_set(v___x_3930_, 0, v___y_3932_);
v___x_3939_ = v___x_3930_;
goto v_reusejp_3938_;
}
else
{
lean_object* v_reuseFailAlloc_3941_; 
v_reuseFailAlloc_3941_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3941_, 0, v___y_3932_);
lean_ctor_set(v_reuseFailAlloc_3941_, 1, v_fn_3926_);
lean_ctor_set(v_reuseFailAlloc_3941_, 2, v___y_3934_);
lean_ctor_set(v_reuseFailAlloc_3941_, 3, v___y_3936_);
v___x_3939_ = v_reuseFailAlloc_3941_;
goto v_reusejp_3938_;
}
v_reusejp_3938_:
{
uint8_t v_tag_3940_; 
v_tag_3940_ = 0;
struct lean_results_1 _res = {v___x_3939_, v_tag_3940_};
return _res;
}
}
else
{
lean_dec(v___y_3934_);
lean_dec(v___y_3932_);
lean_del_object(v___x_3930_);
lean_dec(v_fn_3926_);
struct lean_results_1 _res = {v___y_3936_, v___y_3937_};
return _res;
}
}
else
{
uint8_t v_tag_3942_; 
lean_dec(v___y_3932_);
lean_del_object(v___x_3930_);
lean_dec_ref(v_k_3928_);
lean_dec(v_fn_3926_);
v_tag_3942_ = 1;
struct lean_results_1 _res = {v___y_3934_, v_tag_3942_};
return _res;
}
}
else
{
uint8_t v_tag_3943_; 
lean_del_object(v___x_3930_);
lean_dec_ref(v_k_3928_);
lean_dec_ref(v_args_3927_);
lean_dec(v_fn_3926_);
v_tag_3943_ = 1;
struct lean_results_1 _res = {v___y_3932_, v_tag_3943_};
return _res;
}
}
}
case 15:
{
lean_object* v_args_3945_; lean_object* v___x_3947_; uint8_t v_isShared_3948_; uint8_t v_isSharedCheck_3956_; 
v_args_3945_ = lean_ctor_get(v_code_3246_, 0);
v_isSharedCheck_3956_ = !lean_is_exclusive(v_code_3246_);
if (v_isSharedCheck_3956_ == 0)
{
v___x_3947_ = v_code_3246_;
v_isShared_3948_ = v_isSharedCheck_3956_;
goto v_resetjp_3946_;
}
else
{
lean_inc(v_args_3945_);
lean_dec(v_code_3246_);
v___x_3947_ = lean_box(0);
v_isShared_3948_ = v_isSharedCheck_3956_;
goto v_resetjp_3946_;
}
v_resetjp_3946_:
{
lean_object* v___y_3949_; uint8_t v___y_3950_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_3244_, v_t_3245_, v_args_3945_, v_a_3247_);
v___y_3949_ = _res.v0;
v___y_3950_ = _res.v1;
}
if (v___y_3950_ == 0)
{
lean_object* v___x_3952_; 
if (v_isShared_3948_ == 0)
{
lean_ctor_set(v___x_3947_, 0, v___y_3949_);
v___x_3952_ = v___x_3947_;
goto v_reusejp_3951_;
}
else
{
lean_object* v_reuseFailAlloc_3954_; 
v_reuseFailAlloc_3954_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3954_, 0, v___y_3949_);
v___x_3952_ = v_reuseFailAlloc_3954_;
goto v_reusejp_3951_;
}
v_reusejp_3951_:
{
uint8_t v_tag_3953_; 
v_tag_3953_ = 0;
struct lean_results_1 _res = {v___x_3952_, v_tag_3953_};
return _res;
}
}
else
{
uint8_t v_tag_3955_; 
lean_del_object(v___x_3947_);
v_tag_3955_ = 1;
struct lean_results_1 _res = {v___y_3949_, v_tag_3955_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normFunDeclImp(uint8_t v_pu_3957_, uint8_t v_t_3958_, lean_object* v_decl_3959_, lean_object* v_a_3960_, lean_object* v_a_3961_, lean_object* v_a_3962_, lean_object* v_a_3963_, lean_object* v_a_3964_){
_start:
{
lean_object* v_params_3966_; lean_object* v_type_3967_; lean_object* v_value_3968_; lean_object* v___x_3969_; lean_object* v___y_3970_; uint8_t v___y_3971_; 
v_params_3966_ = lean_ctor_get(v_decl_3959_, 2);
v_type_3967_ = lean_ctor_get(v_decl_3959_, 3);
v_value_3968_ = lean_ctor_get(v_decl_3959_, 4);
lean_inc_ref(v_type_3967_);
v___x_3969_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3957_, v_a_3960_, v_t_3958_, v_type_3967_);
lean_inc_ref(v_params_3966_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_3957_, v_t_3958_, v_params_3966_, v_a_3960_, v_a_3961_, v_a_3962_, v_a_3963_, v_a_3964_);
v___y_3970_ = _res.v0;
v___y_3971_ = _res.v1;
}
if (v___y_3971_ == 0)
{
lean_object* v___y_3972_; uint8_t v___y_3973_; 
lean_inc_ref(v_value_3968_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3957_, v_t_3958_, v_value_3968_, v_a_3960_, v_a_3961_, v_a_3962_, v_a_3963_, v_a_3964_);
v___y_3972_ = _res.v0;
v___y_3973_ = _res.v1;
}
if (v___y_3973_ == 0)
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_3957_, v_decl_3959_, v___x_3969_, v___y_3970_, v___y_3972_, v_a_3962_);
}
else
{
uint8_t v_tag_3976_; 
lean_dec(v___y_3970_);
lean_dec_ref(v___x_3969_);
lean_dec_ref(v_decl_3959_);
v_tag_3976_ = 1;
struct lean_results_1 _res = {v___y_3972_, v_tag_3976_};
return _res;
}
}
else
{
uint8_t v_tag_3977_; 
lean_dec_ref(v___x_3969_);
lean_dec_ref(v_decl_3959_);
v_tag_3977_ = 1;
struct lean_results_1 _res = {v___y_3970_, v_tag_3977_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDeclImp___boxed(lean_object* v_pu_3978_, lean_object* v_t_3979_, lean_object* v_decl_3980_, lean_object* v_a_3981_, lean_object* v_a_3982_, lean_object* v_a_3983_, lean_object* v_a_3984_, lean_object* v_a_3985_, lean_object* v_a_3986_){
_start:
{
uint8_t v_pu_boxed_3987_; uint8_t v_t_boxed_3988_; lean_object* v_res_3989_; 
v_pu_boxed_3987_ = lean_unbox(v_pu_3978_);
v_t_boxed_3988_ = lean_unbox(v_t_3979_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normFunDeclImp(v_pu_boxed_3987_, v_t_boxed_3988_, v_decl_3980_, v_a_3981_, v_a_3982_, v_a_3983_, v_a_3984_, v_a_3985_);
v_res_3989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3989_, 0, _res.v0);
}
lean_dec(v_a_3985_);
lean_dec_ref(v_a_3984_);
lean_dec(v_a_3983_);
lean_dec_ref(v_a_3982_);
lean_dec_ref(v_a_3981_);
return v_res_3989_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4___boxed(lean_object* v_pu_3990_, lean_object* v_t_3991_, lean_object* v_i_3992_, lean_object* v_as_3993_, lean_object* v___y_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_){
_start:
{
uint8_t v_pu_boxed_4000_; uint8_t v_t_boxed_4001_; lean_object* v_res_4002_; 
v_pu_boxed_4000_ = lean_unbox(v_pu_3990_);
v_t_boxed_4001_ = lean_unbox(v_t_3991_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(v_pu_boxed_4000_, v_t_boxed_4001_, v_i_3992_, v_as_3993_, v___y_3994_, v___y_3995_, v___y_3996_, v___y_3997_, v___y_3998_);
v_res_4002_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4002_, 0, _res.v0);
}
lean_dec(v___y_3998_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3996_);
lean_dec_ref(v___y_3995_);
lean_dec_ref(v___y_3994_);
return v_res_4002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCodeImp___boxed(lean_object* v_pu_4003_, lean_object* v_t_4004_, lean_object* v_code_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_, lean_object* v_a_4011_){
_start:
{
uint8_t v_pu_boxed_4012_; uint8_t v_t_boxed_4013_; lean_object* v_res_4014_; 
v_pu_boxed_4012_ = lean_unbox(v_pu_4003_);
v_t_boxed_4013_ = lean_unbox(v_t_4004_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normCodeImp(v_pu_boxed_4012_, v_t_boxed_4013_, v_code_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_);
v_res_4014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4014_, 0, _res.v0);
}
lean_dec(v_a_4010_);
lean_dec_ref(v_a_4009_);
lean_dec(v_a_4008_);
lean_dec_ref(v_a_4007_);
lean_dec_ref(v_a_4006_);
return v_res_4014_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2(uint8_t v_pu_4015_, uint8_t v_t_4016_, uint8_t v_pu_4017_, uint8_t v_t_4018_, lean_object* v_decl_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_){
_start:
{
return l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(v_pu_4017_, v_t_4018_, v_decl_4019_, v___y_4020_, v___y_4022_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___boxed(lean_object* v_pu_4028_, lean_object* v_t_4029_, lean_object* v_pu_4030_, lean_object* v_t_4031_, lean_object* v_decl_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_){
_start:
{
uint8_t v_pu_boxed_4039_; uint8_t v_t_boxed_4040_; uint8_t v_pu_boxed_4041_; uint8_t v_t_boxed_4042_; lean_object* v_res_4043_; 
v_pu_boxed_4039_ = lean_unbox(v_pu_4028_);
v_t_boxed_4040_ = lean_unbox(v_t_4029_);
v_pu_boxed_4041_ = lean_unbox(v_pu_4030_);
v_t_boxed_4042_ = lean_unbox(v_t_4031_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2(v_pu_boxed_4039_, v_t_boxed_4040_, v_pu_boxed_4041_, v_t_boxed_4042_, v_decl_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_);
v_res_4043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4043_, 0, _res.v0);
}
lean_dec(v___y_4037_);
lean_dec_ref(v___y_4036_);
lean_dec(v___y_4035_);
lean_dec_ref(v___y_4034_);
lean_dec_ref(v___y_4033_);
return v_res_4043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3(uint8_t v_pu_4044_, uint8_t v_t_4045_, uint8_t v_pu_4046_, uint8_t v_t_4047_, lean_object* v_args_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_){
_start:
{
return l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_4046_, v_t_4047_, v_args_4048_, v___y_4049_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___boxed(lean_object* v_pu_4057_, lean_object* v_t_4058_, lean_object* v_pu_4059_, lean_object* v_t_4060_, lean_object* v_args_4061_, lean_object* v___y_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_, lean_object* v___y_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_){
_start:
{
uint8_t v_pu_boxed_4068_; uint8_t v_t_boxed_4069_; uint8_t v_pu_boxed_4070_; uint8_t v_t_boxed_4071_; lean_object* v_res_4072_; 
v_pu_boxed_4068_ = lean_unbox(v_pu_4057_);
v_t_boxed_4069_ = lean_unbox(v_t_4058_);
v_pu_boxed_4070_ = lean_unbox(v_pu_4059_);
v_t_boxed_4071_ = lean_unbox(v_t_4060_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3(v_pu_boxed_4068_, v_t_boxed_4069_, v_pu_boxed_4070_, v_t_boxed_4071_, v_args_4061_, v___y_4062_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_);
v_res_4072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4072_, 0, _res.v0);
}
lean_dec(v___y_4066_);
lean_dec_ref(v___y_4065_);
lean_dec(v___y_4064_);
lean_dec_ref(v___y_4063_);
lean_dec_ref(v___y_4062_);
return v_res_4072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0(uint8_t v_pu_4073_, uint8_t v_t_4074_, uint8_t v_pu_4075_, uint8_t v_t_4076_, lean_object* v_ps_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_){
_start:
{
return l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_4075_, v_t_4076_, v_ps_4077_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_, v___y_4082_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___boxed(lean_object* v_pu_4086_, lean_object* v_t_4087_, lean_object* v_pu_4088_, lean_object* v_t_4089_, lean_object* v_ps_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_){
_start:
{
uint8_t v_pu_boxed_4097_; uint8_t v_t_boxed_4098_; uint8_t v_pu_boxed_4099_; uint8_t v_t_boxed_4100_; lean_object* v_res_4101_; 
v_pu_boxed_4097_ = lean_unbox(v_pu_4086_);
v_t_boxed_4098_ = lean_unbox(v_t_4087_);
v_pu_boxed_4099_ = lean_unbox(v_pu_4088_);
v_t_boxed_4100_ = lean_unbox(v_t_4089_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0(v_pu_boxed_4097_, v_t_boxed_4098_, v_pu_boxed_4099_, v_t_boxed_4100_, v_ps_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_);
v_res_4101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4101_, 0, _res.v0);
}
lean_dec(v___y_4095_);
lean_dec_ref(v___y_4094_);
lean_dec(v___y_4093_);
lean_dec_ref(v___y_4092_);
lean_dec_ref(v___y_4091_);
return v_res_4101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0(uint8_t v_pu_4102_, uint8_t v_t_4103_, lean_object* v_i_4104_, lean_object* v_as_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_){
_start:
{
return l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(v_pu_4102_, v_t_4103_, v_i_4104_, v_as_4105_, v___y_4106_, v___y_4108_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___boxed(lean_object* v_pu_4114_, lean_object* v_t_4115_, lean_object* v_i_4116_, lean_object* v_as_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_){
_start:
{
uint8_t v_pu_boxed_4124_; uint8_t v_t_boxed_4125_; lean_object* v_res_4126_; 
v_pu_boxed_4124_ = lean_unbox(v_pu_4114_);
v_t_boxed_4125_ = lean_unbox(v_t_4115_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0(v_pu_boxed_4124_, v_t_boxed_4125_, v_i_4116_, v_as_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_);
v_res_4126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4126_, 0, _res.v0);
}
lean_dec(v___y_4122_);
lean_dec_ref(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec_ref(v___y_4118_);
return v_res_4126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0(uint8_t v_pu_4127_, uint8_t v_t_4128_, lean_object* v_decl_4129_, lean_object* v_inst_4130_, lean_object* v_____do__lift_4131_){
_start:
{
lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; 
v___x_4132_ = lean_box(v_pu_4127_);
v___x_4133_ = lean_box(v_t_4128_);
v___x_4134_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFunDeclImp___boxed), 9, 4);
lean_closure_set(v___x_4134_, 0, v___x_4132_);
lean_closure_set(v___x_4134_, 1, v___x_4133_);
lean_closure_set(v___x_4134_, 2, v_decl_4129_);
lean_closure_set(v___x_4134_, 3, v_____do__lift_4131_);
v___x_4135_ = lean_apply_2(v_inst_4130_, lean_box(0), v___x_4134_);
return v___x_4135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed(lean_object* v_pu_4136_, lean_object* v_t_4137_, lean_object* v_decl_4138_, lean_object* v_inst_4139_, lean_object* v_____do__lift_4140_){
_start:
{
uint8_t v_pu_boxed_4141_; uint8_t v_t_boxed_4142_; lean_object* v_res_4143_; 
v_pu_boxed_4141_ = lean_unbox(v_pu_4136_);
v_t_boxed_4142_ = lean_unbox(v_t_4137_);
v_res_4143_ = l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0(v_pu_boxed_4141_, v_t_boxed_4142_, v_decl_4138_, v_inst_4139_, v_____do__lift_4140_);
return v_res_4143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg(uint8_t v_pu_4144_, uint8_t v_t_4145_, lean_object* v_inst_4146_, lean_object* v_inst_4147_, lean_object* v_inst_4148_, lean_object* v_decl_4149_){
_start:
{
lean_object* v_toBind_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___f_4153_; lean_object* v___x_4154_; 
v_toBind_4150_ = lean_ctor_get(v_inst_4147_, 1);
lean_inc(v_toBind_4150_);
lean_dec_ref(v_inst_4147_);
v___x_4151_ = lean_box(v_pu_4144_);
v___x_4152_ = lean_box(v_t_4145_);
v___f_4153_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4153_, 0, v___x_4151_);
lean_closure_set(v___f_4153_, 1, v___x_4152_);
lean_closure_set(v___f_4153_, 2, v_decl_4149_);
lean_closure_set(v___f_4153_, 3, v_inst_4146_);
v___x_4154_ = lean_apply_4(v_toBind_4150_, lean_box(0), lean_box(0), v_inst_4148_, v___f_4153_);
return v___x_4154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___boxed(lean_object* v_pu_4155_, lean_object* v_t_4156_, lean_object* v_inst_4157_, lean_object* v_inst_4158_, lean_object* v_inst_4159_, lean_object* v_decl_4160_){
_start:
{
uint8_t v_pu_boxed_4161_; uint8_t v_t_boxed_4162_; lean_object* v_res_4163_; 
v_pu_boxed_4161_ = lean_unbox(v_pu_4155_);
v_t_boxed_4162_ = lean_unbox(v_t_4156_);
v_res_4163_ = l_Lean_Compiler_LCNF_normFunDecl___redArg(v_pu_boxed_4161_, v_t_boxed_4162_, v_inst_4157_, v_inst_4158_, v_inst_4159_, v_decl_4160_);
return v_res_4163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl(lean_object* v_m_4164_, uint8_t v_pu_4165_, uint8_t v_t_4166_, lean_object* v_inst_4167_, lean_object* v_inst_4168_, lean_object* v_inst_4169_, lean_object* v_decl_4170_){
_start:
{
lean_object* v_toBind_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___f_4174_; lean_object* v___x_4175_; 
v_toBind_4171_ = lean_ctor_get(v_inst_4168_, 1);
lean_inc(v_toBind_4171_);
lean_dec_ref(v_inst_4168_);
v___x_4172_ = lean_box(v_pu_4165_);
v___x_4173_ = lean_box(v_t_4166_);
v___f_4174_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4174_, 0, v___x_4172_);
lean_closure_set(v___f_4174_, 1, v___x_4173_);
lean_closure_set(v___f_4174_, 2, v_decl_4170_);
lean_closure_set(v___f_4174_, 3, v_inst_4167_);
v___x_4175_ = lean_apply_4(v_toBind_4171_, lean_box(0), lean_box(0), v_inst_4169_, v___f_4174_);
return v___x_4175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___boxed(lean_object* v_m_4176_, lean_object* v_pu_4177_, lean_object* v_t_4178_, lean_object* v_inst_4179_, lean_object* v_inst_4180_, lean_object* v_inst_4181_, lean_object* v_decl_4182_){
_start:
{
uint8_t v_pu_boxed_4183_; uint8_t v_t_boxed_4184_; lean_object* v_res_4185_; 
v_pu_boxed_4183_ = lean_unbox(v_pu_4177_);
v_t_boxed_4184_ = lean_unbox(v_t_4178_);
v_res_4185_ = l_Lean_Compiler_LCNF_normFunDecl(v_m_4176_, v_pu_boxed_4183_, v_t_boxed_4184_, v_inst_4179_, v_inst_4180_, v_inst_4181_, v_decl_4182_);
return v_res_4185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___lam__0(uint8_t v_pu_4186_, uint8_t v_t_4187_, lean_object* v_code_4188_, lean_object* v_inst_4189_, lean_object* v_____do__lift_4190_){
_start:
{
lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; 
v___x_4191_ = lean_box(v_pu_4186_);
v___x_4192_ = lean_box(v_t_4187_);
v___x_4193_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normCodeImp___boxed), 9, 4);
lean_closure_set(v___x_4193_, 0, v___x_4191_);
lean_closure_set(v___x_4193_, 1, v___x_4192_);
lean_closure_set(v___x_4193_, 2, v_code_4188_);
lean_closure_set(v___x_4193_, 3, v_____do__lift_4190_);
v___x_4194_ = lean_apply_2(v_inst_4189_, lean_box(0), v___x_4193_);
return v___x_4194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed(lean_object* v_pu_4195_, lean_object* v_t_4196_, lean_object* v_code_4197_, lean_object* v_inst_4198_, lean_object* v_____do__lift_4199_){
_start:
{
uint8_t v_pu_boxed_4200_; uint8_t v_t_boxed_4201_; lean_object* v_res_4202_; 
v_pu_boxed_4200_ = lean_unbox(v_pu_4195_);
v_t_boxed_4201_ = lean_unbox(v_t_4196_);
v_res_4202_ = l_Lean_Compiler_LCNF_normCode___redArg___lam__0(v_pu_boxed_4200_, v_t_boxed_4201_, v_code_4197_, v_inst_4198_, v_____do__lift_4199_);
return v_res_4202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg(uint8_t v_pu_4203_, uint8_t v_t_4204_, lean_object* v_inst_4205_, lean_object* v_inst_4206_, lean_object* v_inst_4207_, lean_object* v_code_4208_){
_start:
{
lean_object* v_toBind_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___f_4212_; lean_object* v___x_4213_; 
v_toBind_4209_ = lean_ctor_get(v_inst_4206_, 1);
lean_inc(v_toBind_4209_);
lean_dec_ref(v_inst_4206_);
v___x_4210_ = lean_box(v_pu_4203_);
v___x_4211_ = lean_box(v_t_4204_);
v___f_4212_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4212_, 0, v___x_4210_);
lean_closure_set(v___f_4212_, 1, v___x_4211_);
lean_closure_set(v___f_4212_, 2, v_code_4208_);
lean_closure_set(v___f_4212_, 3, v_inst_4205_);
v___x_4213_ = lean_apply_4(v_toBind_4209_, lean_box(0), lean_box(0), v_inst_4207_, v___f_4212_);
return v___x_4213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___boxed(lean_object* v_pu_4214_, lean_object* v_t_4215_, lean_object* v_inst_4216_, lean_object* v_inst_4217_, lean_object* v_inst_4218_, lean_object* v_code_4219_){
_start:
{
uint8_t v_pu_boxed_4220_; uint8_t v_t_boxed_4221_; lean_object* v_res_4222_; 
v_pu_boxed_4220_ = lean_unbox(v_pu_4214_);
v_t_boxed_4221_ = lean_unbox(v_t_4215_);
v_res_4222_ = l_Lean_Compiler_LCNF_normCode___redArg(v_pu_boxed_4220_, v_t_boxed_4221_, v_inst_4216_, v_inst_4217_, v_inst_4218_, v_code_4219_);
return v_res_4222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode(lean_object* v_m_4223_, uint8_t v_pu_4224_, uint8_t v_t_4225_, lean_object* v_inst_4226_, lean_object* v_inst_4227_, lean_object* v_inst_4228_, lean_object* v_code_4229_){
_start:
{
lean_object* v_toBind_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___f_4233_; lean_object* v___x_4234_; 
v_toBind_4230_ = lean_ctor_get(v_inst_4227_, 1);
lean_inc(v_toBind_4230_);
lean_dec_ref(v_inst_4227_);
v___x_4231_ = lean_box(v_pu_4224_);
v___x_4232_ = lean_box(v_t_4225_);
v___f_4233_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4233_, 0, v___x_4231_);
lean_closure_set(v___f_4233_, 1, v___x_4232_);
lean_closure_set(v___f_4233_, 2, v_code_4229_);
lean_closure_set(v___f_4233_, 3, v_inst_4226_);
v___x_4234_ = lean_apply_4(v_toBind_4230_, lean_box(0), lean_box(0), v_inst_4228_, v___f_4233_);
return v___x_4234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___boxed(lean_object* v_m_4235_, lean_object* v_pu_4236_, lean_object* v_t_4237_, lean_object* v_inst_4238_, lean_object* v_inst_4239_, lean_object* v_inst_4240_, lean_object* v_code_4241_){
_start:
{
uint8_t v_pu_boxed_4242_; uint8_t v_t_boxed_4243_; lean_object* v_res_4244_; 
v_pu_boxed_4242_ = lean_unbox(v_pu_4236_);
v_t_boxed_4243_ = lean_unbox(v_t_4237_);
v_res_4244_ = l_Lean_Compiler_LCNF_normCode(v_m_4235_, v_pu_boxed_4242_, v_t_boxed_4243_, v_inst_4238_, v_inst_4239_, v_inst_4240_, v_code_4241_);
return v_res_4244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_replaceExprFVars___redArg(uint8_t v_pu_4245_, lean_object* v_e_4246_, lean_object* v_s_4247_, uint8_t v_translator_4248_){
_start:
{
lean_object* v___x_4250_; uint8_t v_tag_4251_; 
v___x_4250_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_4245_, v_s_4247_, v_translator_4248_, v_e_4246_);
v_tag_4251_ = 0;
struct lean_results_1 _res = {v___x_4250_, v_tag_4251_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___redArg___boxed(lean_object* v_pu_4252_, lean_object* v_e_4253_, lean_object* v_s_4254_, lean_object* v_translator_4255_, lean_object* v_a_4256_){
_start:
{
uint8_t v_pu_boxed_4257_; uint8_t v_translator_boxed_4258_; lean_object* v_res_4259_; 
v_pu_boxed_4257_ = lean_unbox(v_pu_4252_);
v_translator_boxed_4258_ = lean_unbox(v_translator_4255_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_replaceExprFVars___redArg(v_pu_boxed_4257_, v_e_4253_, v_s_4254_, v_translator_boxed_4258_);
v_res_4259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4259_, 0, _res.v0);
}
lean_dec_ref(v_s_4254_);
return v_res_4259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_replaceExprFVars(uint8_t v_pu_4260_, lean_object* v_e_4261_, lean_object* v_s_4262_, uint8_t v_translator_4263_, lean_object* v_a_4264_, lean_object* v_a_4265_, lean_object* v_a_4266_, lean_object* v_a_4267_){
_start:
{
return l_Lean_Compiler_LCNF_replaceExprFVars___redArg(v_pu_4260_, v_e_4261_, v_s_4262_, v_translator_4263_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___boxed(lean_object* v_pu_4271_, lean_object* v_e_4272_, lean_object* v_s_4273_, lean_object* v_translator_4274_, lean_object* v_a_4275_, lean_object* v_a_4276_, lean_object* v_a_4277_, lean_object* v_a_4278_, lean_object* v_a_4279_){
_start:
{
uint8_t v_pu_boxed_4280_; uint8_t v_translator_boxed_4281_; lean_object* v_res_4282_; 
v_pu_boxed_4280_ = lean_unbox(v_pu_4271_);
v_translator_boxed_4281_ = lean_unbox(v_translator_4274_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_replaceExprFVars(v_pu_boxed_4280_, v_e_4272_, v_s_4273_, v_translator_boxed_4281_, v_a_4275_, v_a_4276_, v_a_4277_, v_a_4278_);
v_res_4282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4282_, 0, _res.v0);
}
lean_dec(v_a_4278_);
lean_dec_ref(v_a_4277_);
lean_dec(v_a_4276_);
lean_dec_ref(v_a_4275_);
lean_dec_ref(v_s_4273_);
return v_res_4282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_replaceFVars(uint8_t v_pu_4283_, lean_object* v_code_4284_, lean_object* v_s_4285_, uint8_t v_translator_4286_, lean_object* v_a_4287_, lean_object* v_a_4288_, lean_object* v_a_4289_, lean_object* v_a_4290_){
_start:
{
return l_Lean_Compiler_LCNF_normCodeImp(v_pu_4283_, v_translator_4286_, v_code_4284_, v_s_4285_, v_a_4287_, v_a_4288_, v_a_4289_, v_a_4290_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceFVars___boxed(lean_object* v_pu_4294_, lean_object* v_code_4295_, lean_object* v_s_4296_, lean_object* v_translator_4297_, lean_object* v_a_4298_, lean_object* v_a_4299_, lean_object* v_a_4300_, lean_object* v_a_4301_, lean_object* v_a_4302_){
_start:
{
uint8_t v_pu_boxed_4303_; uint8_t v_translator_boxed_4304_; lean_object* v_res_4305_; 
v_pu_boxed_4303_ = lean_unbox(v_pu_4294_);
v_translator_boxed_4304_ = lean_unbox(v_translator_4297_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_replaceFVars(v_pu_boxed_4303_, v_code_4295_, v_s_4296_, v_translator_boxed_4304_, v_a_4298_, v_a_4299_, v_a_4300_, v_a_4301_);
v_res_4305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4305_, 0, _res.v0);
}
lean_dec(v_a_4301_);
lean_dec_ref(v_a_4300_);
lean_dec(v_a_4299_);
lean_dec_ref(v_a_4298_);
lean_dec_ref(v_s_4296_);
return v_res_4305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshJpName___redArg(lean_object* v_a_4309_){
_start:
{
lean_object* v___x_4311_; 
v___x_4311_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__1));
return l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_4311_, v_a_4309_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg___boxed(lean_object* v_a_4314_, lean_object* v_a_4315_){
_start:
{
lean_object* v_res_4316_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshJpName___redArg(v_a_4314_);
v_res_4316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4316_, 0, _res.v0);
}
lean_dec(v_a_4314_);
return v_res_4316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshJpName(lean_object* v_a_4317_, lean_object* v_a_4318_, lean_object* v_a_4319_, lean_object* v_a_4320_){
_start:
{
return l_Lean_Compiler_LCNF_mkFreshJpName___redArg(v_a_4318_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___boxed(lean_object* v_a_4324_, lean_object* v_a_4325_, lean_object* v_a_4326_, lean_object* v_a_4327_, lean_object* v_a_4328_){
_start:
{
lean_object* v_res_4329_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshJpName(v_a_4324_, v_a_4325_, v_a_4326_, v_a_4327_);
v_res_4329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4329_, 0, _res.v0);
}
lean_dec(v_a_4327_);
lean_dec_ref(v_a_4326_);
lean_dec(v_a_4325_);
lean_dec_ref(v_a_4324_);
return v_res_4329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxParam(uint8_t v_pu_4330_, lean_object* v_type_4331_, uint8_t v_borrow_4332_, lean_object* v_a_4333_, lean_object* v_a_4334_, lean_object* v_a_4335_, lean_object* v_a_4336_){
_start:
{
lean_object* v___x_4338_; lean_object* v___y_4339_; uint8_t v___y_4340_; 
v___x_4338_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkParam___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_4338_, v_a_4334_);
v___y_4339_ = _res.v0;
v___y_4340_ = _res.v1;
}
return l_Lean_Compiler_LCNF_mkParam(v_pu_4330_, v___y_4339_, v_type_4331_, v_borrow_4332_, v_a_4333_, v_a_4334_, v_a_4335_, v_a_4336_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxParam___boxed(lean_object* v_pu_4343_, lean_object* v_type_4344_, lean_object* v_borrow_4345_, lean_object* v_a_4346_, lean_object* v_a_4347_, lean_object* v_a_4348_, lean_object* v_a_4349_, lean_object* v_a_4350_){
_start:
{
uint8_t v_pu_boxed_4351_; uint8_t v_borrow_boxed_4352_; lean_object* v_res_4353_; 
v_pu_boxed_4351_ = lean_unbox(v_pu_4343_);
v_borrow_boxed_4352_ = lean_unbox(v_borrow_4345_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxParam(v_pu_boxed_4351_, v_type_4344_, v_borrow_boxed_4352_, v_a_4346_, v_a_4347_, v_a_4348_, v_a_4349_);
v_res_4353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4353_, 0, _res.v0);
}
lean_dec(v_a_4349_);
lean_dec_ref(v_a_4348_);
lean_dec(v_a_4347_);
lean_dec_ref(v_a_4346_);
return v_res_4353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getConfig___redArg(lean_object* v_a_4354_){
_start:
{
lean_object* v_config_4356_; uint8_t v_tag_4357_; 
v_config_4356_ = lean_ctor_get(v_a_4354_, 0);
v_tag_4357_ = 0;
lean_inc_ref(v_config_4356_);
struct lean_results_1 _res = {v_config_4356_, v_tag_4357_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___redArg___boxed(lean_object* v_a_4358_, lean_object* v_a_4359_){
_start:
{
lean_object* v_res_4360_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_4358_);
v_res_4360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4360_, 0, _res.v0);
}
lean_dec_ref(v_a_4358_);
return v_res_4360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getConfig(lean_object* v_a_4361_, lean_object* v_a_4362_, lean_object* v_a_4363_, lean_object* v_a_4364_){
_start:
{
return l_Lean_Compiler_LCNF_getConfig___redArg(v_a_4361_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___boxed(lean_object* v_a_4368_, lean_object* v_a_4369_, lean_object* v_a_4370_, lean_object* v_a_4371_, lean_object* v_a_4372_){
_start:
{
lean_object* v_res_4373_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig(v_a_4368_, v_a_4369_, v_a_4370_, v_a_4371_);
v_res_4373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4373_, 0, _res.v0);
}
lean_dec(v_a_4371_);
lean_dec_ref(v_a_4370_);
lean_dec(v_a_4369_);
lean_dec_ref(v_a_4368_);
return v_res_4373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CompilerM_run___redArg(lean_object* v_x_4374_, lean_object* v_s_4375_, uint8_t v_phase_4376_, lean_object* v_a_4377_, lean_object* v_a_4378_){
_start:
{
lean_object* v___x_4380_; lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; 
v___x_4380_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4377_);
v___x_4381_ = l_Lean_Compiler_LCNF_toConfigOptions(v___x_4380_);
lean_dec_ref(v___x_4380_);
v___x_4382_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4382_, 0, v___x_4381_);
lean_ctor_set_uint8(v___x_4382_, sizeof(void*)*1, v_phase_4376_);
v___x_4383_ = lean_st_mk_ref(v_s_4375_);
lean_inc(v_a_4378_);
lean_inc_ref(v_a_4377_);
lean_inc(v___x_4383_);
v___x_4384_ = lean_apply_5(v_x_4374_, v___x_4382_, v___x_4383_, v_a_4377_, v_a_4378_, lean_box(0));
if (lean_ptr_tag(v___x_4384_) == 0)
{
lean_object* v_a_4385_; lean_object* v___x_4386_; uint8_t v_tag_4387_; 
v_a_4385_ = lean_ctor_get(v___x_4384_, 0);
lean_inc(v_a_4385_);
lean_dec_ref_known(v___x_4384_, 1);
v___x_4386_ = lean_st_ref_get(v___x_4383_);
lean_dec(v___x_4383_);
lean_dec(v___x_4386_);
v_tag_4387_ = 0;
struct lean_results_1 _res = {v_a_4385_, v_tag_4387_};
return _res;
}
else
{
lean_dec(v___x_4383_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4384_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4384_);
lean_dec_ref(v___x_4384_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___redArg___boxed(lean_object* v_x_4388_, lean_object* v_s_4389_, lean_object* v_phase_4390_, lean_object* v_a_4391_, lean_object* v_a_4392_, lean_object* v_a_4393_){
_start:
{
uint8_t v_phase_boxed_4394_; lean_object* v_res_4395_; 
v_phase_boxed_4394_ = lean_unbox(v_phase_4390_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CompilerM_run___redArg(v_x_4388_, v_s_4389_, v_phase_boxed_4394_, v_a_4391_, v_a_4392_);
v_res_4395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4395_, 0, _res.v0);
}
lean_dec(v_a_4392_);
lean_dec_ref(v_a_4391_);
return v_res_4395_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CompilerM_run(lean_object* v_00_u03b1_4396_, lean_object* v_x_4397_, lean_object* v_s_4398_, uint8_t v_phase_4399_, lean_object* v_a_4400_, lean_object* v_a_4401_){
_start:
{
return l_Lean_Compiler_LCNF_CompilerM_run___redArg(v_x_4397_, v_s_4398_, v_phase_4399_, v_a_4400_, v_a_4401_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___boxed(lean_object* v_00_u03b1_4405_, lean_object* v_x_4406_, lean_object* v_s_4407_, lean_object* v_phase_4408_, lean_object* v_a_4409_, lean_object* v_a_4410_, lean_object* v_a_4411_){
_start:
{
uint8_t v_phase_boxed_4412_; lean_object* v_res_4413_; 
v_phase_boxed_4412_ = lean_unbox(v_phase_4408_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CompilerM_run(v_00_u03b1_4405_, v_x_4406_, v_s_4407_, v_phase_boxed_4412_, v_a_4409_, v_a_4410_);
v_res_4413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4413_, 0, _res.v0);
}
lean_dec(v_a_4410_);
lean_dec_ref(v_a_4409_);
return v_res_4413_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_4414_; 
v___x_4414_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_4414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg(){
_start:
{
lean_object* v___x_4416_; 
v___x_4416_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___boxed(lean_object* v___dummy_4417_){
_start:
{
lean_object* v_res_4418_; 
v_res_4418_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg();
return v_res_4418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default(lean_object* v_00_u03b1_4419_, lean_object* v_00_u03b2_4420_, lean_object* v_inst_4421_, lean_object* v_inst_4422_){
_start:
{
lean_object* v___x_4423_; 
v___x_4423_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___boxed(lean_object* v_00_u03b1_4424_, lean_object* v_00_u03b2_4425_, lean_object* v_inst_4426_, lean_object* v_inst_4427_){
_start:
{
lean_object* v_res_4428_; 
v_res_4428_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default(v_00_u03b1_4424_, v_00_u03b2_4425_, v_inst_4426_, v_inst_4427_);
lean_dec_ref(v_inst_4427_);
lean_dec_ref(v_inst_4426_);
return v_res_4428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg(){
_start:
{
lean_object* v___x_4430_; 
v___x_4430_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg___boxed(lean_object* v___dummy_4431_){
_start:
{
lean_object* v_res_4432_; 
v_res_4432_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg();
return v_res_4432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension(lean_object* v_a_4433_, lean_object* v_a_4434_, lean_object* v_a_4435_, lean_object* v_a_4436_){
_start:
{
lean_object* v___x_4437_; 
v___x_4437_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___boxed(lean_object* v_a_4438_, lean_object* v_a_4439_, lean_object* v_a_4440_, lean_object* v_a_4441_){
_start:
{
lean_object* v_res_4442_; 
v_res_4442_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension(v_a_4438_, v_a_4439_, v_a_4440_, v_a_4441_);
lean_dec_ref(v_a_4441_);
lean_dec_ref(v_a_4440_);
return v_res_4442_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; 
v___x_4446_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__2));
v___x_4447_ = lean_unsigned_to_nat(14u);
v___x_4448_ = lean_unsigned_to_nat(186u);
v___x_4449_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__1));
v___x_4450_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__0));
v___x_4451_ = l_mkPanicMessageWithDecl(v___x_4450_, v___x_4449_, v___x_4448_, v___x_4447_, v___x_4446_);
return v___x_4451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0(lean_object* v_inst_4452_, lean_object* v_inst_4453_, lean_object* v_snd_4454_, lean_object* v_inst_4455_, lean_object* v_s_4456_, lean_object* v_e_4457_){
_start:
{
lean_object* v_fst_4458_; lean_object* v_snd_4459_; lean_object* v___x_4461_; uint8_t v_isShared_4462_; uint8_t v_isSharedCheck_4474_; 
v_fst_4458_ = lean_ctor_get(v_s_4456_, 0);
v_snd_4459_ = lean_ctor_get(v_s_4456_, 1);
v_isSharedCheck_4474_ = !lean_is_exclusive(v_s_4456_);
if (v_isSharedCheck_4474_ == 0)
{
v___x_4461_ = v_s_4456_;
v_isShared_4462_ = v_isSharedCheck_4474_;
goto v_resetjp_4460_;
}
else
{
lean_inc(v_snd_4459_);
lean_inc(v_fst_4458_);
lean_dec(v_s_4456_);
v___x_4461_ = lean_box(0);
v_isShared_4462_ = v_isSharedCheck_4474_;
goto v_resetjp_4460_;
}
v_resetjp_4460_:
{
lean_object* v___x_4463_; lean_object* v___y_4465_; lean_object* v___x_4470_; 
lean_inc_n(v_e_4457_, 2);
v___x_4463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4463_, 0, v_e_4457_);
lean_ctor_set(v___x_4463_, 1, v_fst_4458_);
lean_inc_ref(v_inst_4453_);
lean_inc_ref(v_inst_4452_);
v___x_4470_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_4452_, v_inst_4453_, v_snd_4454_, v_e_4457_);
if (!lean_is_scalar(v___x_4470_))
{
lean_object* v_val_4473_; 
v_val_4473_ = lean_ctor_get(v___x_4470_, 0);
lean_inc(v_val_4473_);
lean_dec_ref_known(v___x_4470_, 1);
v___y_4465_ = v_val_4473_;
goto v___jp_4464_;
}
else
{
lean_object* v___x_4471_; lean_object* v___x_4472_; 
v___x_4471_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3);
v___x_4472_ = l_panic___redArg(v_inst_4455_, v___x_4471_);
v___y_4465_ = v___x_4472_;
goto v___jp_4464_;
}
v___jp_4464_:
{
lean_object* v___x_4466_; lean_object* v___x_4468_; 
v___x_4466_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_4452_, v_inst_4453_, v_snd_4459_, v_e_4457_, v___y_4465_);
if (v_isShared_4462_ == 0)
{
lean_ctor_set(v___x_4461_, 1, v___x_4466_);
lean_ctor_set(v___x_4461_, 0, v___x_4463_);
v___x_4468_ = v___x_4461_;
goto v_reusejp_4467_;
}
else
{
lean_object* v_reuseFailAlloc_4469_; 
v_reuseFailAlloc_4469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4469_, 0, v___x_4463_);
lean_ctor_set(v_reuseFailAlloc_4469_, 1, v___x_4466_);
v___x_4468_ = v_reuseFailAlloc_4469_;
goto v_reusejp_4467_;
}
v_reusejp_4467_:
{
return v___x_4468_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___boxed(lean_object* v_inst_4475_, lean_object* v_inst_4476_, lean_object* v_snd_4477_, lean_object* v_inst_4478_, lean_object* v_s_4479_, lean_object* v_e_4480_){
_start:
{
lean_object* v_res_4481_; 
v_res_4481_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0(v_inst_4475_, v_inst_4476_, v_snd_4477_, v_inst_4478_, v_s_4479_, v_e_4480_);
lean_dec(v_inst_4478_);
lean_dec(v_snd_4477_);
return v_res_4481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1(lean_object* v_inst_4482_, lean_object* v_inst_4483_, lean_object* v_inst_4484_, lean_object* v_oldState_4485_, lean_object* v_newState_4486_, lean_object* v_x_4487_, lean_object* v_s_4488_){
_start:
{
lean_object* v_fst_4489_; lean_object* v_snd_4490_; lean_object* v_fst_4491_; lean_object* v___f_4492_; lean_object* v_newEntries_4493_; lean_object* v___x_4494_; 
v_fst_4489_ = lean_ctor_get(v_newState_4486_, 0);
lean_inc(v_fst_4489_);
v_snd_4490_ = lean_ctor_get(v_newState_4486_, 1);
lean_inc(v_snd_4490_);
lean_dec_ref(v_newState_4486_);
v_fst_4491_ = lean_ctor_get(v_oldState_4485_, 0);
v___f_4492_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_4492_, 0, v_inst_4482_);
lean_closure_set(v___f_4492_, 1, v_inst_4483_);
lean_closure_set(v___f_4492_, 2, v_snd_4490_);
lean_closure_set(v___f_4492_, 3, v_inst_4484_);
v_newEntries_4493_ = l_Lean_takeNewEntries___redArg(v_fst_4489_, v_fst_4491_);
v___x_4494_ = l_List_foldl___redArg(v___f_4492_, v_s_4488_, v_newEntries_4493_);
return v___x_4494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1___boxed(lean_object* v_inst_4495_, lean_object* v_inst_4496_, lean_object* v_inst_4497_, lean_object* v_oldState_4498_, lean_object* v_newState_4499_, lean_object* v_x_4500_, lean_object* v_s_4501_){
_start:
{
lean_object* v_res_4502_; 
v_res_4502_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1(v_inst_4495_, v_inst_4496_, v_inst_4497_, v_oldState_4498_, v_newState_4499_, v_x_4500_, v_s_4501_);
lean_dec(v_x_4500_);
lean_dec_ref(v_oldState_4498_);
return v_res_4502_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0(void){
_start:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; 
v___x_4503_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0);
v___x_4504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4504_, 0, v___x_4503_);
return v___x_4504_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1(void){
_start:
{
lean_object* v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; 
v___x_4505_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0);
v___x_4506_ = lean_box(0);
v___x_4507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4507_, 0, v___x_4506_);
lean_ctor_set(v___x_4507_, 1, v___x_4505_);
return v___x_4507_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2(void){
_start:
{
lean_object* v___x_4508_; lean_object* v___x_4509_; 
v___x_4508_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1);
v___x_4509_ = lean_alloc_closure((void*)(l_instMonadEIO___aux__5___boxed), 4, 3);
lean_closure_set(v___x_4509_, 0, lean_box(0));
lean_closure_set(v___x_4509_, 1, lean_box(0));
lean_closure_set(v___x_4509_, 2, v___x_4508_);
return v___x_4509_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_register___redArg(lean_object* v_inst_4521_, lean_object* v_inst_4522_, lean_object* v_inst_4523_){
_start:
{
lean_object* v___f_4525_; lean_object* v___x_4526_; lean_object* v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; uint8_t v___x_4530_; lean_object* v___y_4531_; uint8_t v___y_4532_; 
v___f_4525_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1___boxed), 7, 3);
lean_closure_set(v___f_4525_, 0, v_inst_4521_);
lean_closure_set(v___f_4525_, 1, v_inst_4522_);
lean_closure_set(v___f_4525_, 2, v_inst_4523_);
v___x_4526_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2);
v___x_4527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4527_, 0, v___f_4525_);
v___x_4528_ = lean_box(0);
v___x_4529_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8));
v___x_4530_ = 0;
{
struct lean_results_1 _res = l_Lean_registerEnvExtension___redArg(v___x_4526_, v___x_4527_, v___x_4528_, v___x_4529_, v___x_4530_, v___x_4530_);
v___y_4531_ = _res.v0;
v___y_4532_ = _res.v1;
}
if (v___y_4532_ == 0)
{
uint8_t v_tag_4533_; 
v_tag_4533_ = 0;
struct lean_results_1 _res = {v___y_4531_, v_tag_4533_};
return _res;
}
else
{
uint8_t v_tag_4534_; 
v_tag_4534_ = 1;
struct lean_results_1 _res = {v___y_4531_, v_tag_4534_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___boxed(lean_object* v_inst_4535_, lean_object* v_inst_4536_, lean_object* v_inst_4537_, lean_object* v_a_4538_){
_start:
{
lean_object* v_res_4539_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CacheExtension_register___redArg(v_inst_4535_, v_inst_4536_, v_inst_4537_);
v_res_4539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4539_, 0, _res.v0);
}
return v_res_4539_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_register(lean_object* v_00_u03b1_4540_, lean_object* v_00_u03b2_4541_, lean_object* v_inst_4542_, lean_object* v_inst_4543_, lean_object* v_inst_4544_){
_start:
{
return l_Lean_Compiler_LCNF_CacheExtension_register___redArg(v_inst_4542_, v_inst_4543_, v_inst_4544_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___boxed(lean_object* v_00_u03b1_4548_, lean_object* v_00_u03b2_4549_, lean_object* v_inst_4550_, lean_object* v_inst_4551_, lean_object* v_inst_4552_, lean_object* v_a_4553_){
_start:
{
lean_object* v_res_4554_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CacheExtension_register(v_00_u03b1_4548_, v_00_u03b2_4549_, v_inst_4550_, v_inst_4551_, v_inst_4552_);
v_res_4554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4554_, 0, _res.v0);
}
return v_res_4554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___lam__0(lean_object* v_a_4555_, lean_object* v_inst_4556_, lean_object* v_inst_4557_, lean_object* v_b_4558_, lean_object* v_x_4559_){
_start:
{
lean_object* v_fst_4560_; lean_object* v_snd_4561_; lean_object* v___x_4563_; uint8_t v_isShared_4564_; uint8_t v_isSharedCheck_4570_; 
v_fst_4560_ = lean_ctor_get(v_x_4559_, 0);
v_snd_4561_ = lean_ctor_get(v_x_4559_, 1);
v_isSharedCheck_4570_ = !lean_is_exclusive(v_x_4559_);
if (v_isSharedCheck_4570_ == 0)
{
v___x_4563_ = v_x_4559_;
v_isShared_4564_ = v_isSharedCheck_4570_;
goto v_resetjp_4562_;
}
else
{
lean_inc(v_snd_4561_);
lean_inc(v_fst_4560_);
lean_dec(v_x_4559_);
v___x_4563_ = lean_box(0);
v_isShared_4564_ = v_isSharedCheck_4570_;
goto v_resetjp_4562_;
}
v_resetjp_4562_:
{
lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4568_; 
lean_inc(v_a_4555_);
v___x_4565_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4565_, 0, v_a_4555_);
lean_ctor_set(v___x_4565_, 1, v_fst_4560_);
v___x_4566_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_4556_, v_inst_4557_, v_snd_4561_, v_a_4555_, v_b_4558_);
if (v_isShared_4564_ == 0)
{
lean_ctor_set(v___x_4563_, 1, v___x_4566_);
lean_ctor_set(v___x_4563_, 0, v___x_4565_);
v___x_4568_ = v___x_4563_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4569_; 
v_reuseFailAlloc_4569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4569_, 0, v___x_4565_);
lean_ctor_set(v_reuseFailAlloc_4569_, 1, v___x_4566_);
v___x_4568_ = v_reuseFailAlloc_4569_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
return v___x_4568_;
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0(void){
_start:
{
lean_object* v___x_4571_; lean_object* v___x_4572_; 
v___x_4571_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0);
v___x_4572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4572_, 0, v___x_4571_);
return v___x_4572_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1(void){
_start:
{
lean_object* v___x_4573_; lean_object* v___x_4574_; 
v___x_4573_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0, &l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0);
v___x_4574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4574_, 0, v___x_4573_);
lean_ctor_set(v___x_4574_, 1, v___x_4573_);
return v___x_4574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(lean_object* v_inst_4575_, lean_object* v_inst_4576_, lean_object* v_ext_4577_, lean_object* v_a_4578_, lean_object* v_b_4579_, lean_object* v_a_4580_){
_start:
{
lean_object* v___f_4582_; lean_object* v___x_4583_; lean_object* v_env_4584_; lean_object* v_nextMacroScope_4585_; lean_object* v_ngen_4586_; lean_object* v_auxDeclNGen_4587_; lean_object* v_traceState_4588_; lean_object* v_recordedDeps_4589_; lean_object* v_messages_4590_; lean_object* v_infoState_4591_; lean_object* v_snapshotTasks_4592_; lean_object* v___x_4594_; uint8_t v_isShared_4595_; uint8_t v_isSharedCheck_4612_; 
v___f_4582_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___lam__0), 5, 4);
lean_closure_set(v___f_4582_, 0, v_a_4578_);
lean_closure_set(v___f_4582_, 1, v_inst_4575_);
lean_closure_set(v___f_4582_, 2, v_inst_4576_);
lean_closure_set(v___f_4582_, 3, v_b_4579_);
v___x_4583_ = lean_st_ref_take(v_a_4580_);
v_env_4584_ = lean_ctor_get(v___x_4583_, 0);
v_nextMacroScope_4585_ = lean_ctor_get(v___x_4583_, 1);
v_ngen_4586_ = lean_ctor_get(v___x_4583_, 2);
v_auxDeclNGen_4587_ = lean_ctor_get(v___x_4583_, 3);
v_traceState_4588_ = lean_ctor_get(v___x_4583_, 4);
v_recordedDeps_4589_ = lean_ctor_get(v___x_4583_, 6);
v_messages_4590_ = lean_ctor_get(v___x_4583_, 7);
v_infoState_4591_ = lean_ctor_get(v___x_4583_, 8);
v_snapshotTasks_4592_ = lean_ctor_get(v___x_4583_, 9);
v_isSharedCheck_4612_ = !lean_is_exclusive(v___x_4583_);
if (v_isSharedCheck_4612_ == 0)
{
lean_object* v_unused_4613_; 
v_unused_4613_ = lean_ctor_get(v___x_4583_, 5);
lean_dec(v_unused_4613_);
v___x_4594_ = v___x_4583_;
v_isShared_4595_ = v_isSharedCheck_4612_;
goto v_resetjp_4593_;
}
else
{
lean_inc(v_snapshotTasks_4592_);
lean_inc(v_infoState_4591_);
lean_inc(v_messages_4590_);
lean_inc(v_recordedDeps_4589_);
lean_inc(v_traceState_4588_);
lean_inc(v_auxDeclNGen_4587_);
lean_inc(v_ngen_4586_);
lean_inc(v_nextMacroScope_4585_);
lean_inc(v_env_4584_);
lean_dec(v___x_4583_);
v___x_4594_ = lean_box(0);
v_isShared_4595_ = v_isSharedCheck_4612_;
goto v_resetjp_4593_;
}
v_resetjp_4593_:
{
lean_object* v_asyncMode_4596_; uint8_t v_logWrites_4597_; lean_object* v___x_4598_; lean_object* v___y_4600_; lean_object* v___x_4607_; uint8_t v___x_4608_; 
v_asyncMode_4596_ = lean_ctor_get(v_ext_4577_, 2);
lean_inc(v_asyncMode_4596_);
v_logWrites_4597_ = lean_ctor_get_uint8(v_ext_4577_, sizeof(void*)*6);
v___x_4598_ = lean_box(0);
v___x_4607_ = lean_box(0);
v___x_4608_ = 1;
if (v_logWrites_4597_ == 0)
{
lean_object* v___x_4609_; 
v___x_4609_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_ext_4577_, v_env_4584_, v___f_4582_, v_asyncMode_4596_, v___x_4607_, v___x_4608_);
lean_dec(v_asyncMode_4596_);
v___y_4600_ = v___x_4609_;
goto v___jp_4599_;
}
else
{
lean_object* v___x_4610_; lean_object* v___x_4611_; 
lean_inc_ref(v_ext_4577_);
v___x_4610_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_ext_4577_, v_env_4584_);
lean_dec_ref(v_env_4584_);
v___x_4611_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_ext_4577_, v___x_4610_, v___f_4582_, v_asyncMode_4596_, v___x_4607_, v___x_4608_);
lean_dec(v_asyncMode_4596_);
v___y_4600_ = v___x_4611_;
goto v___jp_4599_;
}
v___jp_4599_:
{
lean_object* v___x_4601_; lean_object* v___x_4603_; 
v___x_4601_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1, &l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1);
if (v_isShared_4595_ == 0)
{
lean_ctor_set(v___x_4594_, 5, v___x_4601_);
lean_ctor_set(v___x_4594_, 0, v___y_4600_);
v___x_4603_ = v___x_4594_;
goto v_reusejp_4602_;
}
else
{
lean_object* v_reuseFailAlloc_4606_; 
v_reuseFailAlloc_4606_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4606_, 0, v___y_4600_);
lean_ctor_set(v_reuseFailAlloc_4606_, 1, v_nextMacroScope_4585_);
lean_ctor_set(v_reuseFailAlloc_4606_, 2, v_ngen_4586_);
lean_ctor_set(v_reuseFailAlloc_4606_, 3, v_auxDeclNGen_4587_);
lean_ctor_set(v_reuseFailAlloc_4606_, 4, v_traceState_4588_);
lean_ctor_set(v_reuseFailAlloc_4606_, 5, v___x_4601_);
lean_ctor_set(v_reuseFailAlloc_4606_, 6, v_recordedDeps_4589_);
lean_ctor_set(v_reuseFailAlloc_4606_, 7, v_messages_4590_);
lean_ctor_set(v_reuseFailAlloc_4606_, 8, v_infoState_4591_);
lean_ctor_set(v_reuseFailAlloc_4606_, 9, v_snapshotTasks_4592_);
v___x_4603_ = v_reuseFailAlloc_4606_;
goto v_reusejp_4602_;
}
v_reusejp_4602_:
{
lean_object* v___x_4604_; uint8_t v_tag_4605_; 
v___x_4604_ = lean_st_ref_put(v_a_4580_, v___x_4603_);
v_tag_4605_ = 0;
struct lean_results_1 _res = {v___x_4598_, v_tag_4605_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___boxed(lean_object* v_inst_4614_, lean_object* v_inst_4615_, lean_object* v_ext_4616_, lean_object* v_a_4617_, lean_object* v_b_4618_, lean_object* v_a_4619_, lean_object* v_a_4620_){
_start:
{
lean_object* v_res_4621_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(v_inst_4614_, v_inst_4615_, v_ext_4616_, v_a_4617_, v_b_4618_, v_a_4619_);
v_res_4621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4621_, 0, _res.v0);
}
lean_dec(v_a_4619_);
return v_res_4621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_insert(lean_object* v_00_u03b1_4622_, lean_object* v_00_u03b2_4623_, lean_object* v_inst_4624_, lean_object* v_inst_4625_, lean_object* v_inst_4626_, lean_object* v_ext_4627_, lean_object* v_a_4628_, lean_object* v_b_4629_, lean_object* v_a_4630_, lean_object* v_a_4631_){
_start:
{
return l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(v_inst_4624_, v_inst_4625_, v_ext_4627_, v_a_4628_, v_b_4629_, v_a_4631_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___boxed(lean_object* v_00_u03b1_4635_, lean_object* v_00_u03b2_4636_, lean_object* v_inst_4637_, lean_object* v_inst_4638_, lean_object* v_inst_4639_, lean_object* v_ext_4640_, lean_object* v_a_4641_, lean_object* v_b_4642_, lean_object* v_a_4643_, lean_object* v_a_4644_, lean_object* v_a_4645_){
_start:
{
lean_object* v_res_4646_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CacheExtension_insert(v_00_u03b1_4635_, v_00_u03b2_4636_, v_inst_4637_, v_inst_4638_, v_inst_4639_, v_ext_4640_, v_a_4641_, v_b_4642_, v_a_4643_, v_a_4644_);
v_res_4646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4646_, 0, _res.v0);
}
lean_dec(v_a_4644_);
lean_dec_ref(v_a_4643_);
lean_dec(v_inst_4639_);
return v_res_4646_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_4647_; 
v___x_4647_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_4647_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1(void){
_start:
{
lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; 
v___x_4648_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0, &l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0);
v___x_4649_ = lean_box(0);
v___x_4650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4650_, 0, v___x_4649_);
lean_ctor_set(v___x_4650_, 1, v___x_4648_);
return v___x_4650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(lean_object* v_inst_4651_, lean_object* v_inst_4652_, lean_object* v_ext_4653_, lean_object* v_a_4654_, lean_object* v_a_4655_){
_start:
{
lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v_env_4659_; lean_object* v_asyncMode_4660_; lean_object* v___x_4661_; uint8_t v___x_4662_; lean_object* v___x_4663_; lean_object* v_snd_4664_; lean_object* v___x_4665_; uint8_t v_tag_4666_; 
v___x_4657_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1, &l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1);
v___x_4658_ = lean_st_ref_get(v_a_4655_);
v_env_4659_ = lean_ctor_get(v___x_4658_, 0);
lean_inc_ref(v_env_4659_);
lean_dec(v___x_4658_);
v_asyncMode_4660_ = lean_ctor_get(v_ext_4653_, 2);
v___x_4661_ = lean_box(0);
v___x_4662_ = 0;
v___x_4663_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4657_, v_ext_4653_, v_env_4659_, v_asyncMode_4660_, v___x_4661_, v___x_4662_);
lean_dec_ref(v_env_4659_);
v_snd_4664_ = lean_ctor_get(v___x_4663_, 1);
lean_inc(v_snd_4664_);
lean_dec(v___x_4663_);
v___x_4665_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_4651_, v_inst_4652_, v_snd_4664_, v_a_4654_);
lean_dec(v_snd_4664_);
v_tag_4666_ = 0;
struct lean_results_1 _res = {v___x_4665_, v_tag_4666_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___boxed(lean_object* v_inst_4667_, lean_object* v_inst_4668_, lean_object* v_ext_4669_, lean_object* v_a_4670_, lean_object* v_a_4671_, lean_object* v_a_4672_){
_start:
{
lean_object* v_res_4673_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(v_inst_4667_, v_inst_4668_, v_ext_4669_, v_a_4670_, v_a_4671_);
v_res_4673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4673_, 0, _res.v0);
}
lean_dec(v_a_4671_);
lean_dec_ref(v_ext_4669_);
return v_res_4673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CacheExtension_find_x3f(lean_object* v_00_u03b1_4674_, lean_object* v_00_u03b2_4675_, lean_object* v_inst_4676_, lean_object* v_inst_4677_, lean_object* v_inst_4678_, lean_object* v_ext_4679_, lean_object* v_a_4680_, lean_object* v_a_4681_, lean_object* v_a_4682_){
_start:
{
return l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(v_inst_4676_, v_inst_4677_, v_ext_4679_, v_a_4680_, v_a_4682_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___boxed(lean_object* v_00_u03b1_4686_, lean_object* v_00_u03b2_4687_, lean_object* v_inst_4688_, lean_object* v_inst_4689_, lean_object* v_inst_4690_, lean_object* v_ext_4691_, lean_object* v_a_4692_, lean_object* v_a_4693_, lean_object* v_a_4694_, lean_object* v_a_4695_){
_start:
{
lean_object* v_res_4696_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CacheExtension_find_x3f(v_00_u03b1_4686_, v_00_u03b2_4687_, v_inst_4688_, v_inst_4689_, v_inst_4690_, v_ext_4691_, v_a_4692_, v_a_4693_, v_a_4694_);
v_res_4696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4696_, 0, _res.v0);
}
lean_dec(v_a_4694_);
lean_dec_ref(v_a_4693_);
lean_dec_ref(v_ext_4691_);
lean_dec(v_inst_4690_);
return v_res_4696_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_LCtx(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_ConfigOptions(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_LCtx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ConfigOptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_instInhabitedPhase_default = _init_l_Lean_Compiler_LCNF_instInhabitedPhase_default();
l_Lean_Compiler_LCNF_instInhabitedPhase = _init_l_Lean_Compiler_LCNF_instInhabitedPhase();
l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default = _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default();
lean_mark_persistent(l_Lean_Compiler_LCNF_CompilerM_instInhabitedState_default);
l_Lean_Compiler_LCNF_CompilerM_instInhabitedState = _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedState();
lean_mark_persistent(l_Lean_Compiler_LCNF_CompilerM_instInhabitedState);
l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default = _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default();
lean_mark_persistent(l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext_default);
l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext = _init_l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext();
lean_mark_persistent(l_Lean_Compiler_LCNF_CompilerM_instInhabitedContext);
l_Lean_Compiler_LCNF_instMonadCompilerM = _init_l_Lean_Compiler_LCNF_instMonadCompilerM();
lean_mark_persistent(l_Lean_Compiler_LCNF_instMonadCompilerM);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_LCtx(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_ConfigOptions(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_LCtx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_ConfigOptions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_CompilerM(builtin);
}
#ifdef __cplusplus
}
#endif
