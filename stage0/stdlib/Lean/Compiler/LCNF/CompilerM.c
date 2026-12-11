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
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParam(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedEnvExtension_default___redArg();
lean_object* l_Lean_Compiler_LCNF_LCtx_eraseLetDecl(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(uint8_t, lean_object*, lean_object*, uint8_t);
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
lean_object* l_Lean_Compiler_LCNF_LCtx_eraseParams(uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM = (const lean_object*)&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_getType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "unknown free variable "};
static const lean_object* l_Lean_Compiler_LCNF_getType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_getType___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_getType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_getType___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getBinderName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_getParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unknown parameter "};
static const lean_object* l_Lean_Compiler_LCNF_getParam___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_getParam___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_getParam___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_getParam___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getParam(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_getLetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "unknown let-declaration "};
static const lean_object* l_Lean_Compiler_LCNF_getLetDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_getLetDecl___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_getLetDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_getLetDecl___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_getFunDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "unknown local function "};
static const lean_object* l_Lean_Compiler_LCNF_getFunDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_getFunDecl___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_getFunDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_getFunDecl___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecls(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_erase(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_y"};
static const lean_object* l_Lean_Compiler_LCNF_mkParam___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkParam___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_mkParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_mkParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 112, 10, 137, 239, 103, 163, 90)}};
static const lean_object* l_Lean_Compiler_LCNF_mkParam___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_mkParam___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkParam(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkLetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Compiler_LCNF_mkLetDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkLetDecl___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_mkLetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_mkLetDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Compiler_LCNF_mkLetDecl___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_mkLetDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkFunDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_f"};
static const lean_object* l_Lean_Compiler_LCNF_mkFunDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkFunDecl___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_mkFunDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_mkFunDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 65, 185, 154, 193, 83, 240, 170)}};
static const lean_object* l_Lean_Compiler_LCNF_mkFunDecl___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_mkFunDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDeclErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDeclErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkReturnErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkReturnErased___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCodeImp(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDeclImp(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDeclImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCodeImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2(uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3(uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0(uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___redArg(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceFVars(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "_jp"};
static const lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 69, 15, 56, 172, 246, 212, 179)}};
static const lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0(lean_object* v_00_u03b1_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_119_, 0, v___y_113_);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object* v_00_u03b1_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0(v_00_u03b1_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1(lean_object* v_00_u03b1_128_, lean_object* v_00_u03b2_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v___x_137_; 
lean_inc(v___y_135_);
lean_inc_ref(v___y_134_);
lean_inc(v___y_133_);
lean_inc_ref(v___y_132_);
v___x_137_ = lean_apply_5(v___y_130_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, lean_box(0));
if (lean_obj_tag(v___x_137_) == 0)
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
return v___x_139_;
}
else
{
lean_object* v_a_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_147_; 
lean_dec_ref(v___y_131_);
v_a_140_ = lean_ctor_get(v___x_137_, 0);
v_isSharedCheck_147_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_147_ == 0)
{
v___x_142_ = v___x_137_;
v_isShared_143_ = v_isSharedCheck_147_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_a_140_);
lean_dec(v___x_137_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_147_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_145_; 
if (v_isShared_143_ == 0)
{
v___x_145_ = v___x_142_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v_a_140_);
v___x_145_ = v_reuseFailAlloc_146_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
return v___x_145_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object* v_00_u03b1_148_, lean_object* v_00_u03b2_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
lean_object* v_res_157_; 
v_res_157_ = l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1(v_00_u03b1_148_, v_00_u03b2_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_);
lean_dec(v___y_155_);
lean_dec_ref(v___y_154_);
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
return v_res_157_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0(void){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l_instMonadEIO___redArg();
return v___x_158_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1(void){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0, &l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0_once, _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__0);
v___x_160_ = l_StateRefT_x27_instMonad___redArg(v___x_159_);
return v___x_160_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instMonadCompilerM(void){
_start:
{
lean_object* v___x_165_; lean_object* v_toApplicative_166_; lean_object* v_toFunctor_167_; lean_object* v_toSeq_168_; lean_object* v_toSeqLeft_169_; lean_object* v_toSeqRight_170_; lean_object* v___f_171_; lean_object* v___f_172_; lean_object* v___f_173_; lean_object* v___f_174_; lean_object* v___x_175_; lean_object* v___f_176_; lean_object* v___f_177_; lean_object* v___f_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v_toApplicative_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_209_; 
v___x_165_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1, &l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1_once, _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1);
v_toApplicative_166_ = lean_ctor_get(v___x_165_, 0);
v_toFunctor_167_ = lean_ctor_get(v_toApplicative_166_, 0);
v_toSeq_168_ = lean_ctor_get(v_toApplicative_166_, 2);
v_toSeqLeft_169_ = lean_ctor_get(v_toApplicative_166_, 3);
v_toSeqRight_170_ = lean_ctor_get(v_toApplicative_166_, 4);
v___f_171_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__2));
v___f_172_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__3));
lean_inc_ref_n(v_toFunctor_167_, 2);
v___f_173_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_173_, 0, v_toFunctor_167_);
v___f_174_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_174_, 0, v_toFunctor_167_);
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v___f_173_);
lean_ctor_set(v___x_175_, 1, v___f_174_);
lean_inc(v_toSeqRight_170_);
v___f_176_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_176_, 0, v_toSeqRight_170_);
lean_inc(v_toSeqLeft_169_);
v___f_177_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_177_, 0, v_toSeqLeft_169_);
lean_inc(v_toSeq_168_);
v___f_178_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_178_, 0, v_toSeq_168_);
v___x_179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_179_, 0, v___x_175_);
lean_ctor_set(v___x_179_, 1, v___f_171_);
lean_ctor_set(v___x_179_, 2, v___f_178_);
lean_ctor_set(v___x_179_, 3, v___f_177_);
lean_ctor_set(v___x_179_, 4, v___f_176_);
v___x_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
lean_ctor_set(v___x_180_, 1, v___f_172_);
v___x_181_ = l_StateRefT_x27_instMonad___redArg(v___x_180_);
v_toApplicative_182_ = lean_ctor_get(v___x_181_, 0);
v_isSharedCheck_209_ = !lean_is_exclusive(v___x_181_);
if (v_isSharedCheck_209_ == 0)
{
lean_object* v_unused_210_; 
v_unused_210_ = lean_ctor_get(v___x_181_, 1);
lean_dec(v_unused_210_);
v___x_184_ = v___x_181_;
v_isShared_185_ = v_isSharedCheck_209_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_toApplicative_182_);
lean_dec(v___x_181_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_209_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v_toFunctor_186_; lean_object* v_toSeq_187_; lean_object* v_toSeqLeft_188_; lean_object* v_toSeqRight_189_; lean_object* v___x_191_; uint8_t v_isShared_192_; uint8_t v_isSharedCheck_207_; 
v_toFunctor_186_ = lean_ctor_get(v_toApplicative_182_, 0);
v_toSeq_187_ = lean_ctor_get(v_toApplicative_182_, 2);
v_toSeqLeft_188_ = lean_ctor_get(v_toApplicative_182_, 3);
v_toSeqRight_189_ = lean_ctor_get(v_toApplicative_182_, 4);
v_isSharedCheck_207_ = !lean_is_exclusive(v_toApplicative_182_);
if (v_isSharedCheck_207_ == 0)
{
lean_object* v_unused_208_; 
v_unused_208_ = lean_ctor_get(v_toApplicative_182_, 1);
lean_dec(v_unused_208_);
v___x_191_ = v_toApplicative_182_;
v_isShared_192_ = v_isSharedCheck_207_;
goto v_resetjp_190_;
}
else
{
lean_inc(v_toSeqRight_189_);
lean_inc(v_toSeqLeft_188_);
lean_inc(v_toSeq_187_);
lean_inc(v_toFunctor_186_);
lean_dec(v_toApplicative_182_);
v___x_191_ = lean_box(0);
v_isShared_192_ = v_isSharedCheck_207_;
goto v_resetjp_190_;
}
v_resetjp_190_:
{
lean_object* v___f_193_; lean_object* v___f_194_; lean_object* v___f_195_; lean_object* v___f_196_; lean_object* v___x_197_; lean_object* v___f_198_; lean_object* v___f_199_; lean_object* v___f_200_; lean_object* v___x_202_; 
v___f_193_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__4));
v___f_194_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__5));
lean_inc_ref(v_toFunctor_186_);
v___f_195_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_195_, 0, v_toFunctor_186_);
v___f_196_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_196_, 0, v_toFunctor_186_);
v___x_197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_197_, 0, v___f_195_);
lean_ctor_set(v___x_197_, 1, v___f_196_);
v___f_198_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_198_, 0, v_toSeqRight_189_);
v___f_199_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_199_, 0, v_toSeqLeft_188_);
v___f_200_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_200_, 0, v_toSeq_187_);
if (v_isShared_192_ == 0)
{
lean_ctor_set(v___x_191_, 4, v___f_198_);
lean_ctor_set(v___x_191_, 3, v___f_199_);
lean_ctor_set(v___x_191_, 2, v___f_200_);
lean_ctor_set(v___x_191_, 1, v___f_193_);
lean_ctor_set(v___x_191_, 0, v___x_197_);
v___x_202_ = v___x_191_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___f_193_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v___f_200_);
lean_ctor_set(v_reuseFailAlloc_206_, 3, v___f_199_);
lean_ctor_set(v_reuseFailAlloc_206_, 4, v___f_198_);
v___x_202_ = v_reuseFailAlloc_206_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
lean_object* v___x_204_; 
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 1, v___f_194_);
lean_ctor_set(v___x_184_, 0, v___x_202_);
v___x_204_ = v___x_184_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_202_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___f_194_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___redArg(uint8_t v_phase_211_, lean_object* v_x_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v_config_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v_config_218_ = lean_ctor_get(v_a_213_, 0);
lean_inc_ref(v_config_218_);
v___x_219_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_219_, 0, v_config_218_);
lean_ctor_set_uint8(v___x_219_, sizeof(void*)*1, v_phase_211_);
lean_inc(v_a_216_);
lean_inc_ref(v_a_215_);
lean_inc(v_a_214_);
v___x_220_ = lean_apply_5(v_x_212_, v___x_219_, v_a_214_, v_a_215_, v_a_216_, lean_box(0));
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___redArg___boxed(lean_object* v_phase_221_, lean_object* v_x_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_){
_start:
{
uint8_t v_phase_boxed_228_; lean_object* v_res_229_; 
v_phase_boxed_228_ = lean_unbox(v_phase_221_);
v_res_229_ = l_Lean_Compiler_LCNF_withPhase___redArg(v_phase_boxed_228_, v_x_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_);
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase(lean_object* v_00_u03b1_230_, uint8_t v_phase_231_, lean_object* v_x_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_){
_start:
{
lean_object* v_config_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v_config_238_ = lean_ctor_get(v_a_233_, 0);
lean_inc_ref(v_config_238_);
v___x_239_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_239_, 0, v_config_238_);
lean_ctor_set_uint8(v___x_239_, sizeof(void*)*1, v_phase_231_);
lean_inc(v_a_236_);
lean_inc_ref(v_a_235_);
lean_inc(v_a_234_);
v___x_240_ = lean_apply_5(v_x_232_, v___x_239_, v_a_234_, v_a_235_, v_a_236_, lean_box(0));
return v___x_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withPhase___boxed(lean_object* v_00_u03b1_241_, lean_object* v_phase_242_, lean_object* v_x_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_){
_start:
{
uint8_t v_phase_boxed_249_; lean_object* v_res_250_; 
v_phase_boxed_249_ = lean_unbox(v_phase_242_);
v_res_250_ = l_Lean_Compiler_LCNF_withPhase(v_00_u03b1_241_, v_phase_boxed_249_, v_x_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_);
lean_dec(v_a_247_);
lean_dec_ref(v_a_246_);
lean_dec(v_a_245_);
lean_dec_ref(v_a_244_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___redArg(lean_object* v_a_251_){
_start:
{
uint8_t v_phase_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v_phase_253_ = lean_ctor_get_uint8(v_a_251_, sizeof(void*)*1);
v___x_254_ = lean_box(v_phase_253_);
v___x_255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___redArg___boxed(lean_object* v_a_256_, lean_object* v_a_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_256_);
lean_dec_ref(v_a_256_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase(lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_){
_start:
{
lean_object* v___x_264_; 
v___x_264_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_259_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPhase___boxed(lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_Lean_Compiler_LCNF_getPhase(v_a_265_, v_a_266_, v_a_267_, v_a_268_);
lean_dec(v_a_268_);
lean_dec_ref(v_a_267_);
lean_dec(v_a_266_);
lean_dec_ref(v_a_265_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___redArg(lean_object* v_a_271_){
_start:
{
lean_object* v___x_273_; lean_object* v_a_274_; lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_284_; 
v___x_273_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_271_);
v_a_274_ = lean_ctor_get(v___x_273_, 0);
v_isSharedCheck_284_ = !lean_is_exclusive(v___x_273_);
if (v_isSharedCheck_284_ == 0)
{
v___x_276_ = v___x_273_;
v_isShared_277_ = v_isSharedCheck_284_;
goto v_resetjp_275_;
}
else
{
lean_inc(v_a_274_);
lean_dec(v___x_273_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_284_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
uint8_t v___x_278_; uint8_t v___x_279_; lean_object* v___x_280_; lean_object* v___x_282_; 
v___x_278_ = lean_unbox(v_a_274_);
lean_dec(v_a_274_);
v___x_279_ = l_Lean_Compiler_LCNF_Phase_toPurity(v___x_278_);
v___x_280_ = lean_box(v___x_279_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 0, v___x_280_);
v___x_282_ = v___x_276_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_280_);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___redArg___boxed(lean_object* v_a_285_, lean_object* v_a_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_285_);
lean_dec_ref(v_a_285_);
return v_res_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity(lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_){
_start:
{
lean_object* v___x_293_; 
v___x_293_ = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_288_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getPurity___boxed(lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_){
_start:
{
lean_object* v_res_299_; 
v_res_299_ = l_Lean_Compiler_LCNF_getPurity(v_a_294_, v_a_295_, v_a_296_, v_a_297_);
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
lean_dec(v_a_295_);
lean_dec_ref(v_a_294_);
return v_res_299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___redArg(lean_object* v_a_300_){
_start:
{
lean_object* v___x_302_; lean_object* v_a_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_317_; 
v___x_302_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_300_);
v_a_303_ = lean_ctor_get(v___x_302_, 0);
v_isSharedCheck_317_ = !lean_is_exclusive(v___x_302_);
if (v_isSharedCheck_317_ == 0)
{
v___x_305_ = v___x_302_;
v_isShared_306_ = v_isSharedCheck_317_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_a_303_);
lean_dec(v___x_302_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_317_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
uint8_t v___x_313_; 
v___x_313_ = lean_unbox(v_a_303_);
lean_dec(v_a_303_);
if (v___x_313_ == 0)
{
uint8_t v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
lean_del_object(v___x_305_);
v___x_314_ = 1;
v___x_315_ = lean_box(v___x_314_);
v___x_316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_316_, 0, v___x_315_);
return v___x_316_;
}
else
{
goto v___jp_307_;
}
v___jp_307_:
{
uint8_t v___x_308_; lean_object* v___x_309_; lean_object* v___x_311_; 
v___x_308_ = 0;
v___x_309_ = lean_box(v___x_308_);
if (v_isShared_306_ == 0)
{
lean_ctor_set(v___x_305_, 0, v___x_309_);
v___x_311_ = v___x_305_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v___x_309_);
v___x_311_ = v_reuseFailAlloc_312_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
return v___x_311_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___redArg___boxed(lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Lean_Compiler_LCNF_inBasePhase___redArg(v_a_318_);
lean_dec_ref(v_a_318_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase(lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l_Lean_Compiler_LCNF_inBasePhase___redArg(v_a_321_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___boxed(lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v_res_332_; 
v_res_332_ = l_Lean_Compiler_LCNF_inBasePhase(v_a_327_, v_a_328_, v_a_329_, v_a_330_);
lean_dec(v_a_330_);
lean_dec_ref(v_a_329_);
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
return v_res_332_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0(void){
_start:
{
lean_object* v___x_333_; 
v___x_333_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_333_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1(void){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0);
v___x_335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
return v___x_335_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2(void){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_336_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1);
v___x_337_ = lean_unsigned_to_nat(0u);
v___x_338_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_338_, 0, v___x_337_);
lean_ctor_set(v___x_338_, 1, v___x_337_);
lean_ctor_set(v___x_338_, 2, v___x_337_);
lean_ctor_set(v___x_338_, 3, v___x_337_);
lean_ctor_set(v___x_338_, 4, v___x_336_);
lean_ctor_set(v___x_338_, 5, v___x_336_);
lean_ctor_set(v___x_338_, 6, v___x_336_);
lean_ctor_set(v___x_338_, 7, v___x_336_);
lean_ctor_set(v___x_338_, 8, v___x_336_);
lean_ctor_set(v___x_338_, 9, v___x_336_);
lean_ctor_set(v___x_338_, 10, v___x_336_);
return v___x_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0(lean_object* v_msgData_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_){
_start:
{
lean_object* v___x_345_; lean_object* v_env_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
v___x_345_ = lean_st_ref_get(v___y_343_);
v_env_346_ = lean_ctor_get(v___x_345_, 0);
lean_inc_ref(v_env_346_);
lean_dec(v___x_345_);
v___x_347_ = lean_st_ref_get(v___y_341_);
v___x_348_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_340_);
if (lean_obj_tag(v___x_348_) == 0)
{
lean_object* v_a_349_; lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_370_; 
v_a_349_ = lean_ctor_get(v___x_348_, 0);
v_isSharedCheck_370_ = !lean_is_exclusive(v___x_348_);
if (v_isSharedCheck_370_ == 0)
{
v___x_351_ = v___x_348_;
v_isShared_352_ = v_isSharedCheck_370_;
goto v_resetjp_350_;
}
else
{
lean_inc(v_a_349_);
lean_dec(v___x_348_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_370_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
lean_object* v_lctx_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_368_; 
v_lctx_353_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_368_ == 0)
{
lean_object* v_unused_369_; 
v_unused_369_ = lean_ctor_get(v___x_347_, 1);
lean_dec(v_unused_369_);
v___x_355_ = v___x_347_;
v_isShared_356_ = v_isSharedCheck_368_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_lctx_353_);
lean_dec(v___x_347_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_368_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
uint8_t v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_363_; 
v___x_357_ = lean_unbox(v_a_349_);
lean_dec(v_a_349_);
v___x_358_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_353_, v___x_357_);
lean_dec_ref(v_lctx_353_);
v___x_359_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_342_);
v___x_360_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2);
v___x_361_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_361_, 0, v_env_346_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
lean_ctor_set(v___x_361_, 2, v___x_358_);
lean_ctor_set(v___x_361_, 3, v___x_359_);
if (v_isShared_356_ == 0)
{
lean_ctor_set_tag(v___x_355_, 3);
lean_ctor_set(v___x_355_, 1, v_msgData_339_);
lean_ctor_set(v___x_355_, 0, v___x_361_);
v___x_363_ = v___x_355_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_361_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_msgData_339_);
v___x_363_ = v_reuseFailAlloc_367_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
lean_object* v___x_365_; 
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 0, v___x_363_);
v___x_365_ = v___x_351_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_363_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
}
}
}
else
{
lean_object* v_a_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_378_; 
lean_dec(v___x_347_);
lean_dec_ref(v_env_346_);
lean_dec_ref(v_msgData_339_);
v_a_371_ = lean_ctor_get(v___x_348_, 0);
v_isSharedCheck_378_ = !lean_is_exclusive(v___x_348_);
if (v_isSharedCheck_378_ == 0)
{
v___x_373_ = v___x_348_;
v_isShared_374_ = v_isSharedCheck_378_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_a_371_);
lean_dec(v___x_348_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_378_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_376_; 
if (v_isShared_374_ == 0)
{
v___x_376_ = v___x_373_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v_a_371_);
v___x_376_ = v_reuseFailAlloc_377_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
return v___x_376_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed(lean_object* v_msgData_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0(v_msgData_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(lean_object* v_msg_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_ref_394_; lean_object* v___x_395_; lean_object* v_env_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v_ref_394_ = lean_ctor_get(v___y_391_, 2);
v___x_395_ = lean_st_ref_get(v___y_392_);
v_env_396_ = lean_ctor_get(v___x_395_, 0);
lean_inc_ref(v_env_396_);
lean_dec(v___x_395_);
v___x_397_ = lean_st_ref_get(v___y_390_);
v___x_398_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_389_);
if (lean_obj_tag(v___x_398_) == 0)
{
lean_object* v_a_399_; lean_object* v___x_401_; uint8_t v_isShared_402_; uint8_t v_isSharedCheck_421_; 
v_a_399_ = lean_ctor_get(v___x_398_, 0);
v_isSharedCheck_421_ = !lean_is_exclusive(v___x_398_);
if (v_isSharedCheck_421_ == 0)
{
v___x_401_ = v___x_398_;
v_isShared_402_ = v_isSharedCheck_421_;
goto v_resetjp_400_;
}
else
{
lean_inc(v_a_399_);
lean_dec(v___x_398_);
v___x_401_ = lean_box(0);
v_isShared_402_ = v_isSharedCheck_421_;
goto v_resetjp_400_;
}
v_resetjp_400_:
{
lean_object* v_lctx_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_419_; 
v_lctx_403_ = lean_ctor_get(v___x_397_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v___x_397_);
if (v_isSharedCheck_419_ == 0)
{
lean_object* v_unused_420_; 
v_unused_420_ = lean_ctor_get(v___x_397_, 1);
lean_dec(v_unused_420_);
v___x_405_ = v___x_397_;
v_isShared_406_ = v_isSharedCheck_419_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_lctx_403_);
lean_dec(v___x_397_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_419_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
uint8_t v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_413_; 
v___x_407_ = lean_unbox(v_a_399_);
lean_dec(v_a_399_);
v___x_408_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_403_, v___x_407_);
lean_dec_ref(v_lctx_403_);
v___x_409_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_391_);
v___x_410_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2);
v___x_411_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_411_, 0, v_env_396_);
lean_ctor_set(v___x_411_, 1, v___x_410_);
lean_ctor_set(v___x_411_, 2, v___x_408_);
lean_ctor_set(v___x_411_, 3, v___x_409_);
if (v_isShared_406_ == 0)
{
lean_ctor_set_tag(v___x_405_, 3);
lean_ctor_set(v___x_405_, 1, v_msg_388_);
lean_ctor_set(v___x_405_, 0, v___x_411_);
v___x_413_ = v___x_405_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_411_);
lean_ctor_set(v_reuseFailAlloc_418_, 1, v_msg_388_);
v___x_413_ = v_reuseFailAlloc_418_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
lean_object* v___x_414_; lean_object* v___x_416_; 
lean_inc(v_ref_394_);
v___x_414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_414_, 0, v_ref_394_);
lean_ctor_set(v___x_414_, 1, v___x_413_);
if (v_isShared_402_ == 0)
{
lean_ctor_set_tag(v___x_401_, 1);
lean_ctor_set(v___x_401_, 0, v___x_414_);
v___x_416_ = v___x_401_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v___x_414_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
return v___x_416_;
}
}
}
}
}
else
{
lean_object* v_a_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_429_; 
lean_dec(v___x_397_);
lean_dec_ref(v_env_396_);
lean_dec_ref(v_msg_388_);
v_a_422_ = lean_ctor_get(v___x_398_, 0);
v_isSharedCheck_429_ = !lean_is_exclusive(v___x_398_);
if (v_isSharedCheck_429_ == 0)
{
v___x_424_ = v___x_398_;
v_isShared_425_ = v_isSharedCheck_429_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_a_422_);
lean_dec(v___x_398_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_429_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v___x_427_; 
if (v_isShared_425_ == 0)
{
v___x_427_ = v___x_424_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v_a_422_);
v___x_427_ = v_reuseFailAlloc_428_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
return v___x_427_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg___boxed(lean_object* v_msg_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v_msg_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec(v___y_432_);
lean_dec_ref(v___y_431_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1(lean_object* v_00_u03b1_437_, lean_object* v_msg_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v_msg_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___boxed(lean_object* v_00_u03b1_445_, lean_object* v_msg_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
lean_object* v_res_452_; 
v_res_452_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1(v_00_u03b1_445_, v_msg_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
lean_dec(v___y_448_);
lean_dec_ref(v___y_447_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(lean_object* v_a_453_, lean_object* v_x_454_){
_start:
{
if (lean_obj_tag(v_x_454_) == 0)
{
lean_object* v___x_455_; 
v___x_455_ = lean_box(0);
return v___x_455_;
}
else
{
lean_object* v_key_456_; lean_object* v_value_457_; lean_object* v_tail_458_; uint8_t v___x_459_; 
v_key_456_ = lean_ctor_get(v_x_454_, 0);
v_value_457_ = lean_ctor_get(v_x_454_, 1);
v_tail_458_ = lean_ctor_get(v_x_454_, 2);
v___x_459_ = l_Lean_instBEqFVarId_beq(v_key_456_, v_a_453_);
if (v___x_459_ == 0)
{
v_x_454_ = v_tail_458_;
goto _start;
}
else
{
lean_object* v___x_461_; 
lean_inc(v_value_457_);
v___x_461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_461_, 0, v_value_457_);
return v___x_461_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg___boxed(lean_object* v_a_462_, lean_object* v_x_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(v_a_462_, v_x_463_);
lean_dec(v_x_463_);
lean_dec(v_a_462_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(lean_object* v_m_465_, lean_object* v_a_466_){
_start:
{
lean_object* v_buckets_467_; lean_object* v___x_468_; uint64_t v___x_469_; uint64_t v___x_470_; uint64_t v___x_471_; uint64_t v_fold_472_; uint64_t v___x_473_; uint64_t v___x_474_; uint64_t v___x_475_; size_t v___x_476_; size_t v___x_477_; size_t v___x_478_; size_t v___x_479_; size_t v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v_buckets_467_ = lean_ctor_get(v_m_465_, 1);
v___x_468_ = lean_array_get_size(v_buckets_467_);
v___x_469_ = l_Lean_instHashableFVarId_hash(v_a_466_);
v___x_470_ = 32ULL;
v___x_471_ = lean_uint64_shift_right(v___x_469_, v___x_470_);
v_fold_472_ = lean_uint64_xor(v___x_469_, v___x_471_);
v___x_473_ = 16ULL;
v___x_474_ = lean_uint64_shift_right(v_fold_472_, v___x_473_);
v___x_475_ = lean_uint64_xor(v_fold_472_, v___x_474_);
v___x_476_ = lean_uint64_to_usize(v___x_475_);
v___x_477_ = lean_usize_of_nat(v___x_468_);
v___x_478_ = ((size_t)1ULL);
v___x_479_ = lean_usize_sub(v___x_477_, v___x_478_);
v___x_480_ = lean_usize_land(v___x_476_, v___x_479_);
v___x_481_ = lean_array_uget_borrowed(v_buckets_467_, v___x_480_);
v___x_482_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(v_a_466_, v___x_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg___boxed(lean_object* v_m_483_, lean_object* v_a_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_m_483_, v_a_484_);
lean_dec(v_a_484_);
lean_dec_ref(v_m_483_);
return v_res_485_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getType___closed__1(void){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = ((lean_object*)(l_Lean_Compiler_LCNF_getType___closed__0));
v___x_488_ = l_Lean_stringToMessageData(v___x_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getType(lean_object* v_fvarId_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_){
_start:
{
lean_object* v___x_495_; lean_object* v_lctx_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_561_; 
v___x_495_ = lean_st_ref_get(v_a_491_);
v_lctx_496_ = lean_ctor_get(v___x_495_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_495_);
if (v_isSharedCheck_561_ == 0)
{
lean_object* v_unused_562_; 
v_unused_562_ = lean_ctor_get(v___x_495_, 1);
lean_dec(v_unused_562_);
v___x_498_ = v___x_495_;
v_isShared_499_ = v_isSharedCheck_561_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_lctx_496_);
lean_dec(v___x_495_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_561_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_500_; 
v___x_500_ = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_490_);
if (lean_obj_tag(v___x_500_) == 0)
{
lean_object* v_a_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_552_; 
v_a_501_ = lean_ctor_get(v___x_500_, 0);
v_isSharedCheck_552_ = !lean_is_exclusive(v___x_500_);
if (v_isSharedCheck_552_ == 0)
{
v___x_503_ = v___x_500_;
v_isShared_504_ = v_isSharedCheck_552_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_a_501_);
lean_dec(v___x_500_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_552_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___y_506_; lean_object* v___y_520_; lean_object* v___y_535_; uint8_t v___x_549_; 
v___x_549_ = lean_unbox(v_a_501_);
if (v___x_549_ == 0)
{
lean_object* v_letDeclsPure_550_; 
v_letDeclsPure_550_ = lean_ctor_get(v_lctx_496_, 2);
lean_inc_ref(v_letDeclsPure_550_);
v___y_535_ = v_letDeclsPure_550_;
goto v___jp_534_;
}
else
{
lean_object* v_letDeclsImpure_551_; 
v_letDeclsImpure_551_ = lean_ctor_get(v_lctx_496_, 3);
lean_inc_ref(v_letDeclsImpure_551_);
v___y_535_ = v_letDeclsImpure_551_;
goto v___jp_534_;
}
v___jp_505_:
{
lean_object* v___x_507_; 
v___x_507_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_506_, v_fvarId_489_);
lean_dec_ref(v___y_506_);
if (lean_obj_tag(v___x_507_) == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_511_; 
lean_del_object(v___x_503_);
v___x_508_ = lean_obj_once(&l_Lean_Compiler_LCNF_getType___closed__1, &l_Lean_Compiler_LCNF_getType___closed__1_once, _init_l_Lean_Compiler_LCNF_getType___closed__1);
v___x_509_ = l_Lean_MessageData_ofName(v_fvarId_489_);
if (v_isShared_499_ == 0)
{
lean_ctor_set_tag(v___x_498_, 7);
lean_ctor_set(v___x_498_, 1, v___x_509_);
lean_ctor_set(v___x_498_, 0, v___x_508_);
v___x_511_ = v___x_498_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v___x_509_);
v___x_511_ = v_reuseFailAlloc_513_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
lean_object* v___x_512_; 
v___x_512_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_511_, v_a_490_, v_a_491_, v_a_492_, v_a_493_);
return v___x_512_;
}
}
else
{
lean_object* v_val_514_; lean_object* v_type_515_; lean_object* v___x_517_; 
lean_del_object(v___x_498_);
lean_dec(v_fvarId_489_);
v_val_514_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_val_514_);
lean_dec_ref_known(v___x_507_, 1);
v_type_515_ = lean_ctor_get(v_val_514_, 3);
lean_inc_ref(v_type_515_);
lean_dec(v_val_514_);
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v_type_515_);
v___x_517_ = v___x_503_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_type_515_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
}
v___jp_519_:
{
lean_object* v___x_521_; 
v___x_521_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_520_, v_fvarId_489_);
lean_dec_ref(v___y_520_);
if (lean_obj_tag(v___x_521_) == 0)
{
uint8_t v___x_522_; 
v___x_522_ = lean_unbox(v_a_501_);
lean_dec(v_a_501_);
if (v___x_522_ == 0)
{
lean_object* v_funDeclsPure_523_; 
v_funDeclsPure_523_ = lean_ctor_get(v_lctx_496_, 4);
lean_inc_ref(v_funDeclsPure_523_);
lean_dec_ref(v_lctx_496_);
v___y_506_ = v_funDeclsPure_523_;
goto v___jp_505_;
}
else
{
lean_object* v_funDeclsImpure_524_; 
v_funDeclsImpure_524_ = lean_ctor_get(v_lctx_496_, 5);
lean_inc_ref(v_funDeclsImpure_524_);
lean_dec_ref(v_lctx_496_);
v___y_506_ = v_funDeclsImpure_524_;
goto v___jp_505_;
}
}
else
{
lean_object* v_val_525_; lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_533_; 
lean_del_object(v___x_503_);
lean_dec(v_a_501_);
lean_del_object(v___x_498_);
lean_dec_ref(v_lctx_496_);
lean_dec(v_fvarId_489_);
v_val_525_ = lean_ctor_get(v___x_521_, 0);
v_isSharedCheck_533_ = !lean_is_exclusive(v___x_521_);
if (v_isSharedCheck_533_ == 0)
{
v___x_527_ = v___x_521_;
v_isShared_528_ = v_isSharedCheck_533_;
goto v_resetjp_526_;
}
else
{
lean_inc(v_val_525_);
lean_dec(v___x_521_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_533_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
lean_object* v_type_529_; lean_object* v___x_531_; 
v_type_529_ = lean_ctor_get(v_val_525_, 2);
lean_inc_ref(v_type_529_);
lean_dec(v_val_525_);
if (v_isShared_528_ == 0)
{
lean_ctor_set_tag(v___x_527_, 0);
lean_ctor_set(v___x_527_, 0, v_type_529_);
v___x_531_ = v___x_527_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v_type_529_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
return v___x_531_;
}
}
}
}
v___jp_534_:
{
lean_object* v___x_536_; 
v___x_536_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_535_, v_fvarId_489_);
lean_dec_ref(v___y_535_);
if (lean_obj_tag(v___x_536_) == 0)
{
uint8_t v___x_537_; 
v___x_537_ = lean_unbox(v_a_501_);
if (v___x_537_ == 0)
{
lean_object* v_paramsPure_538_; 
v_paramsPure_538_ = lean_ctor_get(v_lctx_496_, 0);
lean_inc_ref(v_paramsPure_538_);
v___y_520_ = v_paramsPure_538_;
goto v___jp_519_;
}
else
{
lean_object* v_paramsImpure_539_; 
v_paramsImpure_539_ = lean_ctor_get(v_lctx_496_, 1);
lean_inc_ref(v_paramsImpure_539_);
v___y_520_ = v_paramsImpure_539_;
goto v___jp_519_;
}
}
else
{
lean_object* v_val_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_548_; 
lean_del_object(v___x_503_);
lean_dec(v_a_501_);
lean_del_object(v___x_498_);
lean_dec_ref(v_lctx_496_);
lean_dec(v_fvarId_489_);
v_val_540_ = lean_ctor_get(v___x_536_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v___x_536_);
if (v_isSharedCheck_548_ == 0)
{
v___x_542_ = v___x_536_;
v_isShared_543_ = v_isSharedCheck_548_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_val_540_);
lean_dec(v___x_536_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_548_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v_type_544_; lean_object* v___x_546_; 
v_type_544_ = lean_ctor_get(v_val_540_, 2);
lean_inc_ref(v_type_544_);
lean_dec(v_val_540_);
if (v_isShared_543_ == 0)
{
lean_ctor_set_tag(v___x_542_, 0);
lean_ctor_set(v___x_542_, 0, v_type_544_);
v___x_546_ = v___x_542_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_type_544_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
}
}
}
}
else
{
lean_object* v_a_553_; lean_object* v___x_555_; uint8_t v_isShared_556_; uint8_t v_isSharedCheck_560_; 
lean_del_object(v___x_498_);
lean_dec_ref(v_lctx_496_);
lean_dec(v_fvarId_489_);
v_a_553_ = lean_ctor_get(v___x_500_, 0);
v_isSharedCheck_560_ = !lean_is_exclusive(v___x_500_);
if (v_isSharedCheck_560_ == 0)
{
v___x_555_ = v___x_500_;
v_isShared_556_ = v_isSharedCheck_560_;
goto v_resetjp_554_;
}
else
{
lean_inc(v_a_553_);
lean_dec(v___x_500_);
v___x_555_ = lean_box(0);
v_isShared_556_ = v_isSharedCheck_560_;
goto v_resetjp_554_;
}
v_resetjp_554_:
{
lean_object* v___x_558_; 
if (v_isShared_556_ == 0)
{
v___x_558_ = v___x_555_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v_a_553_);
v___x_558_ = v_reuseFailAlloc_559_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
return v___x_558_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getType___boxed(lean_object* v_fvarId_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Lean_Compiler_LCNF_getType(v_fvarId_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_);
lean_dec(v_a_567_);
lean_dec_ref(v_a_566_);
lean_dec(v_a_565_);
lean_dec_ref(v_a_564_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0(lean_object* v_00_u03b2_570_, lean_object* v_m_571_, lean_object* v_a_572_){
_start:
{
lean_object* v___x_573_; 
v___x_573_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_m_571_, v_a_572_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___boxed(lean_object* v_00_u03b2_574_, lean_object* v_m_575_, lean_object* v_a_576_){
_start:
{
lean_object* v_res_577_; 
v_res_577_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0(v_00_u03b2_574_, v_m_575_, v_a_576_);
lean_dec(v_a_576_);
lean_dec_ref(v_m_575_);
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0(lean_object* v_00_u03b2_578_, lean_object* v_a_579_, lean_object* v_x_580_){
_start:
{
lean_object* v___x_581_; 
v___x_581_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(v_a_579_, v_x_580_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___boxed(lean_object* v_00_u03b2_582_, lean_object* v_a_583_, lean_object* v_x_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0(v_00_u03b2_582_, v_a_583_, v_x_584_);
lean_dec(v_x_584_);
lean_dec(v_a_583_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getBinderName(lean_object* v_fvarId_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_){
_start:
{
lean_object* v___x_592_; lean_object* v_lctx_593_; lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_658_; 
v___x_592_ = lean_st_ref_get(v_a_588_);
v_lctx_593_ = lean_ctor_get(v___x_592_, 0);
v_isSharedCheck_658_ = !lean_is_exclusive(v___x_592_);
if (v_isSharedCheck_658_ == 0)
{
lean_object* v_unused_659_; 
v_unused_659_ = lean_ctor_get(v___x_592_, 1);
lean_dec(v_unused_659_);
v___x_595_ = v___x_592_;
v_isShared_596_ = v_isSharedCheck_658_;
goto v_resetjp_594_;
}
else
{
lean_inc(v_lctx_593_);
lean_dec(v___x_592_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_658_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v___x_597_; 
v___x_597_ = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_587_);
if (lean_obj_tag(v___x_597_) == 0)
{
lean_object* v_a_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_649_; 
v_a_598_ = lean_ctor_get(v___x_597_, 0);
v_isSharedCheck_649_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_649_ == 0)
{
v___x_600_ = v___x_597_;
v_isShared_601_ = v_isSharedCheck_649_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_a_598_);
lean_dec(v___x_597_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_649_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___y_603_; lean_object* v___y_617_; lean_object* v___y_632_; uint8_t v___x_646_; 
v___x_646_ = lean_unbox(v_a_598_);
if (v___x_646_ == 0)
{
lean_object* v_letDeclsPure_647_; 
v_letDeclsPure_647_ = lean_ctor_get(v_lctx_593_, 2);
lean_inc_ref(v_letDeclsPure_647_);
v___y_632_ = v_letDeclsPure_647_;
goto v___jp_631_;
}
else
{
lean_object* v_letDeclsImpure_648_; 
v_letDeclsImpure_648_ = lean_ctor_get(v_lctx_593_, 3);
lean_inc_ref(v_letDeclsImpure_648_);
v___y_632_ = v_letDeclsImpure_648_;
goto v___jp_631_;
}
v___jp_602_:
{
lean_object* v___x_604_; 
v___x_604_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_603_, v_fvarId_586_);
lean_dec_ref(v___y_603_);
if (lean_obj_tag(v___x_604_) == 0)
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_608_; 
lean_del_object(v___x_600_);
v___x_605_ = lean_obj_once(&l_Lean_Compiler_LCNF_getType___closed__1, &l_Lean_Compiler_LCNF_getType___closed__1_once, _init_l_Lean_Compiler_LCNF_getType___closed__1);
v___x_606_ = l_Lean_MessageData_ofName(v_fvarId_586_);
if (v_isShared_596_ == 0)
{
lean_ctor_set_tag(v___x_595_, 7);
lean_ctor_set(v___x_595_, 1, v___x_606_);
lean_ctor_set(v___x_595_, 0, v___x_605_);
v___x_608_ = v___x_595_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_605_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v___x_606_);
v___x_608_ = v_reuseFailAlloc_610_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
lean_object* v___x_609_; 
v___x_609_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_608_, v_a_587_, v_a_588_, v_a_589_, v_a_590_);
return v___x_609_;
}
}
else
{
lean_object* v_val_611_; lean_object* v_binderName_612_; lean_object* v___x_614_; 
lean_del_object(v___x_595_);
lean_dec(v_fvarId_586_);
v_val_611_ = lean_ctor_get(v___x_604_, 0);
lean_inc(v_val_611_);
lean_dec_ref_known(v___x_604_, 1);
v_binderName_612_ = lean_ctor_get(v_val_611_, 1);
lean_inc(v_binderName_612_);
lean_dec(v_val_611_);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 0, v_binderName_612_);
v___x_614_ = v___x_600_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v_binderName_612_);
v___x_614_ = v_reuseFailAlloc_615_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
return v___x_614_;
}
}
}
v___jp_616_:
{
lean_object* v___x_618_; 
v___x_618_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_617_, v_fvarId_586_);
lean_dec_ref(v___y_617_);
if (lean_obj_tag(v___x_618_) == 0)
{
uint8_t v___x_619_; 
v___x_619_ = lean_unbox(v_a_598_);
lean_dec(v_a_598_);
if (v___x_619_ == 0)
{
lean_object* v_funDeclsPure_620_; 
v_funDeclsPure_620_ = lean_ctor_get(v_lctx_593_, 4);
lean_inc_ref(v_funDeclsPure_620_);
lean_dec_ref(v_lctx_593_);
v___y_603_ = v_funDeclsPure_620_;
goto v___jp_602_;
}
else
{
lean_object* v_funDeclsImpure_621_; 
v_funDeclsImpure_621_ = lean_ctor_get(v_lctx_593_, 5);
lean_inc_ref(v_funDeclsImpure_621_);
lean_dec_ref(v_lctx_593_);
v___y_603_ = v_funDeclsImpure_621_;
goto v___jp_602_;
}
}
else
{
lean_object* v_val_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_630_; 
lean_del_object(v___x_600_);
lean_dec(v_a_598_);
lean_del_object(v___x_595_);
lean_dec_ref(v_lctx_593_);
lean_dec(v_fvarId_586_);
v_val_622_ = lean_ctor_get(v___x_618_, 0);
v_isSharedCheck_630_ = !lean_is_exclusive(v___x_618_);
if (v_isSharedCheck_630_ == 0)
{
v___x_624_ = v___x_618_;
v_isShared_625_ = v_isSharedCheck_630_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_val_622_);
lean_dec(v___x_618_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_630_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v_binderName_626_; lean_object* v___x_628_; 
v_binderName_626_ = lean_ctor_get(v_val_622_, 1);
lean_inc(v_binderName_626_);
lean_dec(v_val_622_);
if (v_isShared_625_ == 0)
{
lean_ctor_set_tag(v___x_624_, 0);
lean_ctor_set(v___x_624_, 0, v_binderName_626_);
v___x_628_ = v___x_624_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_binderName_626_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
}
}
v___jp_631_:
{
lean_object* v___x_633_; 
v___x_633_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_632_, v_fvarId_586_);
lean_dec_ref(v___y_632_);
if (lean_obj_tag(v___x_633_) == 0)
{
uint8_t v___x_634_; 
v___x_634_ = lean_unbox(v_a_598_);
if (v___x_634_ == 0)
{
lean_object* v_paramsPure_635_; 
v_paramsPure_635_ = lean_ctor_get(v_lctx_593_, 0);
lean_inc_ref(v_paramsPure_635_);
v___y_617_ = v_paramsPure_635_;
goto v___jp_616_;
}
else
{
lean_object* v_paramsImpure_636_; 
v_paramsImpure_636_ = lean_ctor_get(v_lctx_593_, 1);
lean_inc_ref(v_paramsImpure_636_);
v___y_617_ = v_paramsImpure_636_;
goto v___jp_616_;
}
}
else
{
lean_object* v_val_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_645_; 
lean_del_object(v___x_600_);
lean_dec(v_a_598_);
lean_del_object(v___x_595_);
lean_dec_ref(v_lctx_593_);
lean_dec(v_fvarId_586_);
v_val_637_ = lean_ctor_get(v___x_633_, 0);
v_isSharedCheck_645_ = !lean_is_exclusive(v___x_633_);
if (v_isSharedCheck_645_ == 0)
{
v___x_639_ = v___x_633_;
v_isShared_640_ = v_isSharedCheck_645_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_val_637_);
lean_dec(v___x_633_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_645_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v_binderName_641_; lean_object* v___x_643_; 
v_binderName_641_ = lean_ctor_get(v_val_637_, 1);
lean_inc(v_binderName_641_);
lean_dec(v_val_637_);
if (v_isShared_640_ == 0)
{
lean_ctor_set_tag(v___x_639_, 0);
lean_ctor_set(v___x_639_, 0, v_binderName_641_);
v___x_643_ = v___x_639_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v_binderName_641_);
v___x_643_ = v_reuseFailAlloc_644_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
return v___x_643_;
}
}
}
}
}
}
else
{
lean_object* v_a_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_657_; 
lean_del_object(v___x_595_);
lean_dec_ref(v_lctx_593_);
lean_dec(v_fvarId_586_);
v_a_650_ = lean_ctor_get(v___x_597_, 0);
v_isSharedCheck_657_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_657_ == 0)
{
v___x_652_ = v___x_597_;
v_isShared_653_ = v_isSharedCheck_657_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_a_650_);
lean_dec(v___x_597_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_657_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_655_; 
if (v_isShared_653_ == 0)
{
v___x_655_ = v___x_652_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v_a_650_);
v___x_655_ = v_reuseFailAlloc_656_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
return v___x_655_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getBinderName___boxed(lean_object* v_fvarId_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l_Lean_Compiler_LCNF_getBinderName(v_fvarId_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
lean_dec(v_a_664_);
lean_dec_ref(v_a_663_);
lean_dec(v_a_662_);
lean_dec_ref(v_a_661_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___redArg(uint8_t v_pu_667_, lean_object* v_fvarId_668_, lean_object* v_a_669_){
_start:
{
lean_object* v___x_671_; lean_object* v___y_673_; 
v___x_671_ = lean_st_ref_get(v_a_669_);
if (v_pu_667_ == 0)
{
lean_object* v_lctx_676_; lean_object* v_paramsPure_677_; 
v_lctx_676_ = lean_ctor_get(v___x_671_, 0);
lean_inc_ref(v_lctx_676_);
lean_dec(v___x_671_);
v_paramsPure_677_ = lean_ctor_get(v_lctx_676_, 0);
lean_inc_ref(v_paramsPure_677_);
lean_dec_ref(v_lctx_676_);
v___y_673_ = v_paramsPure_677_;
goto v___jp_672_;
}
else
{
lean_object* v_lctx_678_; lean_object* v_paramsImpure_679_; 
v_lctx_678_ = lean_ctor_get(v___x_671_, 0);
lean_inc_ref(v_lctx_678_);
lean_dec(v___x_671_);
v_paramsImpure_679_ = lean_ctor_get(v_lctx_678_, 1);
lean_inc_ref(v_paramsImpure_679_);
lean_dec_ref(v_lctx_678_);
v___y_673_ = v_paramsImpure_679_;
goto v___jp_672_;
}
v___jp_672_:
{
lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_674_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_673_, v_fvarId_668_);
lean_dec_ref(v___y_673_);
v___x_675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_675_, 0, v___x_674_);
return v___x_675_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___redArg___boxed(lean_object* v_pu_680_, lean_object* v_fvarId_681_, lean_object* v_a_682_, lean_object* v_a_683_){
_start:
{
uint8_t v_pu_boxed_684_; lean_object* v_res_685_; 
v_pu_boxed_684_ = lean_unbox(v_pu_680_);
v_res_685_ = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_boxed_684_, v_fvarId_681_, v_a_682_);
lean_dec(v_a_682_);
lean_dec(v_fvarId_681_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f(uint8_t v_pu_686_, lean_object* v_fvarId_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_){
_start:
{
lean_object* v___x_693_; 
v___x_693_ = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_686_, v_fvarId_687_, v_a_689_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___boxed(lean_object* v_pu_694_, lean_object* v_fvarId_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_){
_start:
{
uint8_t v_pu_boxed_701_; lean_object* v_res_702_; 
v_pu_boxed_701_ = lean_unbox(v_pu_694_);
v_res_702_ = l_Lean_Compiler_LCNF_findParam_x3f(v_pu_boxed_701_, v_fvarId_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_);
lean_dec(v_a_699_);
lean_dec_ref(v_a_698_);
lean_dec(v_a_697_);
lean_dec_ref(v_a_696_);
lean_dec(v_fvarId_695_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t v_pu_703_, lean_object* v_fvarId_704_, lean_object* v_a_705_){
_start:
{
lean_object* v___x_707_; lean_object* v___y_709_; 
v___x_707_ = lean_st_ref_get(v_a_705_);
if (v_pu_703_ == 0)
{
lean_object* v_lctx_712_; lean_object* v_letDeclsPure_713_; 
v_lctx_712_ = lean_ctor_get(v___x_707_, 0);
lean_inc_ref(v_lctx_712_);
lean_dec(v___x_707_);
v_letDeclsPure_713_ = lean_ctor_get(v_lctx_712_, 2);
lean_inc_ref(v_letDeclsPure_713_);
lean_dec_ref(v_lctx_712_);
v___y_709_ = v_letDeclsPure_713_;
goto v___jp_708_;
}
else
{
lean_object* v_lctx_714_; lean_object* v_letDeclsImpure_715_; 
v_lctx_714_ = lean_ctor_get(v___x_707_, 0);
lean_inc_ref(v_lctx_714_);
lean_dec(v___x_707_);
v_letDeclsImpure_715_ = lean_ctor_get(v_lctx_714_, 3);
lean_inc_ref(v_letDeclsImpure_715_);
lean_dec_ref(v_lctx_714_);
v___y_709_ = v_letDeclsImpure_715_;
goto v___jp_708_;
}
v___jp_708_:
{
lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_710_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_709_, v_fvarId_704_);
lean_dec_ref(v___y_709_);
v___x_711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
return v___x_711_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg___boxed(lean_object* v_pu_716_, lean_object* v_fvarId_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
uint8_t v_pu_boxed_720_; lean_object* v_res_721_; 
v_pu_boxed_720_ = lean_unbox(v_pu_716_);
v_res_721_ = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_boxed_720_, v_fvarId_717_, v_a_718_);
lean_dec(v_a_718_);
lean_dec(v_fvarId_717_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f(uint8_t v_pu_722_, lean_object* v_fvarId_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_722_, v_fvarId_723_, v_a_725_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___boxed(lean_object* v_pu_730_, lean_object* v_fvarId_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_){
_start:
{
uint8_t v_pu_boxed_737_; lean_object* v_res_738_; 
v_pu_boxed_737_ = lean_unbox(v_pu_730_);
v_res_738_ = l_Lean_Compiler_LCNF_findLetDecl_x3f(v_pu_boxed_737_, v_fvarId_731_, v_a_732_, v_a_733_, v_a_734_, v_a_735_);
lean_dec(v_a_735_);
lean_dec_ref(v_a_734_);
lean_dec(v_a_733_);
lean_dec_ref(v_a_732_);
lean_dec(v_fvarId_731_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t v_pu_739_, lean_object* v_fvarId_740_, lean_object* v_a_741_){
_start:
{
lean_object* v___x_743_; lean_object* v___y_745_; 
v___x_743_ = lean_st_ref_get(v_a_741_);
if (v_pu_739_ == 0)
{
lean_object* v_lctx_748_; lean_object* v_funDeclsPure_749_; 
v_lctx_748_ = lean_ctor_get(v___x_743_, 0);
lean_inc_ref(v_lctx_748_);
lean_dec(v___x_743_);
v_funDeclsPure_749_ = lean_ctor_get(v_lctx_748_, 4);
lean_inc_ref(v_funDeclsPure_749_);
lean_dec_ref(v_lctx_748_);
v___y_745_ = v_funDeclsPure_749_;
goto v___jp_744_;
}
else
{
lean_object* v_lctx_750_; lean_object* v_funDeclsImpure_751_; 
v_lctx_750_ = lean_ctor_get(v___x_743_, 0);
lean_inc_ref(v_lctx_750_);
lean_dec(v___x_743_);
v_funDeclsImpure_751_ = lean_ctor_get(v_lctx_750_, 5);
lean_inc_ref(v_funDeclsImpure_751_);
lean_dec_ref(v_lctx_750_);
v___y_745_ = v_funDeclsImpure_751_;
goto v___jp_744_;
}
v___jp_744_:
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_745_, v_fvarId_740_);
lean_dec_ref(v___y_745_);
v___x_747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_747_, 0, v___x_746_);
return v___x_747_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg___boxed(lean_object* v_pu_752_, lean_object* v_fvarId_753_, lean_object* v_a_754_, lean_object* v_a_755_){
_start:
{
uint8_t v_pu_boxed_756_; lean_object* v_res_757_; 
v_pu_boxed_756_ = lean_unbox(v_pu_752_);
v_res_757_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_boxed_756_, v_fvarId_753_, v_a_754_);
lean_dec(v_a_754_);
lean_dec(v_fvarId_753_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f(uint8_t v_pu_758_, lean_object* v_fvarId_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_758_, v_fvarId_759_, v_a_761_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___boxed(lean_object* v_pu_766_, lean_object* v_fvarId_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_){
_start:
{
uint8_t v_pu_boxed_773_; lean_object* v_res_774_; 
v_pu_boxed_773_ = lean_unbox(v_pu_766_);
v_res_774_ = l_Lean_Compiler_LCNF_findFunDecl_x3f(v_pu_boxed_773_, v_fvarId_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
lean_dec(v_a_771_);
lean_dec_ref(v_a_770_);
lean_dec(v_a_769_);
lean_dec_ref(v_a_768_);
lean_dec(v_fvarId_767_);
return v_res_774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t v_pu_775_, lean_object* v_fvarId_776_, lean_object* v_a_777_){
_start:
{
lean_object* v___x_779_; lean_object* v_a_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_800_; 
v___x_779_ = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_775_, v_fvarId_776_, v_a_777_);
v_a_780_ = lean_ctor_get(v___x_779_, 0);
v_isSharedCheck_800_ = !lean_is_exclusive(v___x_779_);
if (v_isSharedCheck_800_ == 0)
{
v___x_782_ = v___x_779_;
v_isShared_783_ = v_isSharedCheck_800_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_a_780_);
lean_dec(v___x_779_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_800_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
if (lean_obj_tag(v_a_780_) == 0)
{
lean_object* v___x_784_; lean_object* v___x_786_; 
v___x_784_ = lean_box(0);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 0, v___x_784_);
v___x_786_ = v___x_782_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v___x_784_);
v___x_786_ = v_reuseFailAlloc_787_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
return v___x_786_;
}
}
else
{
lean_object* v_val_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_799_; 
v_val_788_ = lean_ctor_get(v_a_780_, 0);
v_isSharedCheck_799_ = !lean_is_exclusive(v_a_780_);
if (v_isSharedCheck_799_ == 0)
{
v___x_790_ = v_a_780_;
v_isShared_791_ = v_isSharedCheck_799_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_val_788_);
lean_dec(v_a_780_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_799_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v_value_792_; lean_object* v___x_794_; 
v_value_792_ = lean_ctor_get(v_val_788_, 3);
lean_inc(v_value_792_);
lean_dec(v_val_788_);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 0, v_value_792_);
v___x_794_ = v___x_790_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v_value_792_);
v___x_794_ = v_reuseFailAlloc_798_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_796_; 
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 0, v___x_794_);
v___x_796_ = v___x_782_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v___x_794_);
v___x_796_ = v_reuseFailAlloc_797_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
return v___x_796_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg___boxed(lean_object* v_pu_801_, lean_object* v_fvarId_802_, lean_object* v_a_803_, lean_object* v_a_804_){
_start:
{
uint8_t v_pu_boxed_805_; lean_object* v_res_806_; 
v_pu_boxed_805_ = lean_unbox(v_pu_801_);
v_res_806_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v_pu_boxed_805_, v_fvarId_802_, v_a_803_);
lean_dec(v_a_803_);
lean_dec(v_fvarId_802_);
return v_res_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f(uint8_t v_pu_807_, lean_object* v_fvarId_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_){
_start:
{
lean_object* v___x_814_; 
v___x_814_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v_pu_807_, v_fvarId_808_, v_a_810_);
return v___x_814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___boxed(lean_object* v_pu_815_, lean_object* v_fvarId_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_){
_start:
{
uint8_t v_pu_boxed_822_; lean_object* v_res_823_; 
v_pu_boxed_822_ = lean_unbox(v_pu_815_);
v_res_823_ = l_Lean_Compiler_LCNF_findLetValue_x3f(v_pu_boxed_822_, v_fvarId_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_);
lean_dec(v_a_820_);
lean_dec_ref(v_a_819_);
lean_dec(v_a_818_);
lean_dec_ref(v_a_817_);
lean_dec(v_fvarId_816_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___redArg(lean_object* v_fvarId_824_, lean_object* v_a_825_, lean_object* v_a_826_){
_start:
{
uint8_t v___x_832_; lean_object* v___x_833_; 
v___x_832_ = 0;
v___x_833_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_832_, v_fvarId_824_, v_a_825_);
if (lean_obj_tag(v___x_833_) == 0)
{
lean_object* v_a_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_861_; 
v_a_834_ = lean_ctor_get(v___x_833_, 0);
v_isSharedCheck_861_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_861_ == 0)
{
v___x_836_ = v___x_833_;
v_isShared_837_ = v_isSharedCheck_861_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_a_834_);
lean_dec(v___x_833_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_861_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
if (lean_obj_tag(v_a_834_) == 0)
{
lean_del_object(v___x_836_);
goto v___jp_828_;
}
else
{
lean_object* v_val_838_; 
v_val_838_ = lean_ctor_get(v_a_834_, 0);
lean_inc(v_val_838_);
lean_dec_ref_known(v_a_834_, 1);
if (lean_obj_tag(v_val_838_) == 3)
{
lean_object* v_declName_839_; lean_object* v___x_840_; lean_object* v_env_847_; uint8_t v___x_848_; lean_object* v___x_849_; 
v_declName_839_ = lean_ctor_get(v_val_838_, 0);
lean_inc(v_declName_839_);
lean_dec_ref_known(v_val_838_, 3);
v___x_840_ = lean_st_ref_get(v_a_826_);
v_env_847_ = lean_ctor_get(v___x_840_, 0);
lean_inc_ref(v_env_847_);
lean_dec(v___x_840_);
v___x_848_ = 0;
v___x_849_ = l_Lean_Environment_find_x3f(v_env_847_, v_declName_839_, v___x_848_);
if (lean_obj_tag(v___x_849_) == 0)
{
goto v___jp_841_;
}
else
{
lean_object* v_val_850_; 
v_val_850_ = lean_ctor_get(v___x_849_, 0);
lean_inc(v_val_850_);
lean_dec_ref_known(v___x_849_, 1);
if (lean_obj_tag(v_val_850_) == 6)
{
lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_859_; 
lean_del_object(v___x_836_);
v_isSharedCheck_859_ = !lean_is_exclusive(v_val_850_);
if (v_isSharedCheck_859_ == 0)
{
lean_object* v_unused_860_; 
v_unused_860_ = lean_ctor_get(v_val_850_, 0);
lean_dec(v_unused_860_);
v___x_852_ = v_val_850_;
v_isShared_853_ = v_isSharedCheck_859_;
goto v_resetjp_851_;
}
else
{
lean_dec(v_val_850_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_859_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
uint8_t v___x_854_; lean_object* v___x_855_; lean_object* v___x_857_; 
v___x_854_ = 1;
v___x_855_ = lean_box(v___x_854_);
if (v_isShared_853_ == 0)
{
lean_ctor_set_tag(v___x_852_, 0);
lean_ctor_set(v___x_852_, 0, v___x_855_);
v___x_857_ = v___x_852_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v___x_855_);
v___x_857_ = v_reuseFailAlloc_858_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
return v___x_857_;
}
}
}
else
{
lean_dec(v_val_850_);
goto v___jp_841_;
}
}
v___jp_841_:
{
uint8_t v___x_842_; lean_object* v___x_843_; lean_object* v___x_845_; 
v___x_842_ = 0;
v___x_843_ = lean_box(v___x_842_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 0, v___x_843_);
v___x_845_ = v___x_836_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v___x_843_);
v___x_845_ = v_reuseFailAlloc_846_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
return v___x_845_;
}
}
}
else
{
lean_dec(v_val_838_);
lean_del_object(v___x_836_);
goto v___jp_828_;
}
}
}
}
else
{
lean_object* v_a_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_869_; 
v_a_862_ = lean_ctor_get(v___x_833_, 0);
v_isSharedCheck_869_ = !lean_is_exclusive(v___x_833_);
if (v_isSharedCheck_869_ == 0)
{
v___x_864_ = v___x_833_;
v_isShared_865_ = v_isSharedCheck_869_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_a_862_);
lean_dec(v___x_833_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_869_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v___x_867_; 
if (v_isShared_865_ == 0)
{
v___x_867_ = v___x_864_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v_a_862_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
}
v___jp_828_:
{
uint8_t v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_829_ = 0;
v___x_830_ = lean_box(v___x_829_);
v___x_831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_831_, 0, v___x_830_);
return v___x_831_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___redArg___boxed(lean_object* v_fvarId_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l_Lean_Compiler_LCNF_isConstructorApp___redArg(v_fvarId_870_, v_a_871_, v_a_872_);
lean_dec(v_a_872_);
lean_dec(v_a_871_);
lean_dec(v_fvarId_870_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp(lean_object* v_fvarId_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_){
_start:
{
lean_object* v___x_881_; 
v___x_881_ = l_Lean_Compiler_LCNF_isConstructorApp___redArg(v_fvarId_875_, v_a_877_, v_a_879_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___boxed(lean_object* v_fvarId_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_){
_start:
{
lean_object* v_res_888_; 
v_res_888_ = l_Lean_Compiler_LCNF_isConstructorApp(v_fvarId_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_);
lean_dec(v_a_886_);
lean_dec_ref(v_a_885_);
lean_dec(v_a_884_);
lean_dec_ref(v_a_883_);
lean_dec(v_fvarId_882_);
return v_res_888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(lean_object* v_arg_889_, lean_object* v_a_890_, lean_object* v_a_891_){
_start:
{
if (lean_obj_tag(v_arg_889_) == 1)
{
lean_object* v_fvarId_893_; lean_object* v___x_894_; 
v_fvarId_893_ = lean_ctor_get(v_arg_889_, 0);
v___x_894_ = l_Lean_Compiler_LCNF_isConstructorApp___redArg(v_fvarId_893_, v_a_890_, v_a_891_);
return v___x_894_;
}
else
{
uint8_t v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_895_ = 0;
v___x_896_ = lean_box(v___x_895_);
v___x_897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
return v___x_897_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg___boxed(lean_object* v_arg_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_){
_start:
{
lean_object* v_res_902_; 
v_res_902_ = l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(v_arg_898_, v_a_899_, v_a_900_);
lean_dec(v_a_900_);
lean_dec(v_a_899_);
lean_dec(v_arg_898_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp(uint8_t v_pu_903_, lean_object* v_arg_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_){
_start:
{
lean_object* v___x_910_; 
v___x_910_ = l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(v_arg_904_, v_a_906_, v_a_908_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___boxed(lean_object* v_pu_911_, lean_object* v_arg_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_){
_start:
{
uint8_t v_pu_boxed_918_; lean_object* v_res_919_; 
v_pu_boxed_918_ = lean_unbox(v_pu_911_);
v_res_919_ = l_Lean_Compiler_LCNF_Arg_isConstructorApp(v_pu_boxed_918_, v_arg_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_);
lean_dec(v_a_916_);
lean_dec_ref(v_a_915_);
lean_dec(v_a_914_);
lean_dec_ref(v_a_913_);
lean_dec(v_arg_912_);
return v_res_919_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getParam___closed__1(void){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_921_ = ((lean_object*)(l_Lean_Compiler_LCNF_getParam___closed__0));
v___x_922_ = l_Lean_stringToMessageData(v___x_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getParam(uint8_t v_pu_923_, lean_object* v_fvarId_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_){
_start:
{
lean_object* v___x_930_; lean_object* v_a_931_; lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_943_; 
v___x_930_ = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_923_, v_fvarId_924_, v_a_926_);
v_a_931_ = lean_ctor_get(v___x_930_, 0);
v_isSharedCheck_943_ = !lean_is_exclusive(v___x_930_);
if (v_isSharedCheck_943_ == 0)
{
v___x_933_ = v___x_930_;
v_isShared_934_ = v_isSharedCheck_943_;
goto v_resetjp_932_;
}
else
{
lean_inc(v_a_931_);
lean_dec(v___x_930_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_943_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
if (lean_obj_tag(v_a_931_) == 0)
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
lean_del_object(v___x_933_);
v___x_935_ = lean_obj_once(&l_Lean_Compiler_LCNF_getParam___closed__1, &l_Lean_Compiler_LCNF_getParam___closed__1_once, _init_l_Lean_Compiler_LCNF_getParam___closed__1);
v___x_936_ = l_Lean_MessageData_ofName(v_fvarId_924_);
v___x_937_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_937_, 0, v___x_935_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
v___x_938_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_937_, v_a_925_, v_a_926_, v_a_927_, v_a_928_);
return v___x_938_;
}
else
{
lean_object* v_val_939_; lean_object* v___x_941_; 
lean_dec(v_fvarId_924_);
v_val_939_ = lean_ctor_get(v_a_931_, 0);
lean_inc(v_val_939_);
lean_dec_ref_known(v_a_931_, 1);
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 0, v_val_939_);
v___x_941_ = v___x_933_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v_val_939_);
v___x_941_ = v_reuseFailAlloc_942_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
return v___x_941_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getParam___boxed(lean_object* v_pu_944_, lean_object* v_fvarId_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_){
_start:
{
uint8_t v_pu_boxed_951_; lean_object* v_res_952_; 
v_pu_boxed_951_ = lean_unbox(v_pu_944_);
v_res_952_ = l_Lean_Compiler_LCNF_getParam(v_pu_boxed_951_, v_fvarId_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_);
lean_dec(v_a_949_);
lean_dec_ref(v_a_948_);
lean_dec(v_a_947_);
lean_dec_ref(v_a_946_);
return v_res_952_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getLetDecl___closed__1(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = ((lean_object*)(l_Lean_Compiler_LCNF_getLetDecl___closed__0));
v___x_955_ = l_Lean_stringToMessageData(v___x_954_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getLetDecl(uint8_t v_pu_956_, lean_object* v_fvarId_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_){
_start:
{
lean_object* v___x_963_; lean_object* v_a_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_976_; 
v___x_963_ = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_956_, v_fvarId_957_, v_a_959_);
v_a_964_ = lean_ctor_get(v___x_963_, 0);
v_isSharedCheck_976_ = !lean_is_exclusive(v___x_963_);
if (v_isSharedCheck_976_ == 0)
{
v___x_966_ = v___x_963_;
v_isShared_967_ = v_isSharedCheck_976_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_a_964_);
lean_dec(v___x_963_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_976_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
if (lean_obj_tag(v_a_964_) == 0)
{
lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
lean_del_object(v___x_966_);
v___x_968_ = lean_obj_once(&l_Lean_Compiler_LCNF_getLetDecl___closed__1, &l_Lean_Compiler_LCNF_getLetDecl___closed__1_once, _init_l_Lean_Compiler_LCNF_getLetDecl___closed__1);
v___x_969_ = l_Lean_MessageData_ofName(v_fvarId_957_);
v___x_970_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_968_);
lean_ctor_set(v___x_970_, 1, v___x_969_);
v___x_971_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_970_, v_a_958_, v_a_959_, v_a_960_, v_a_961_);
return v___x_971_;
}
else
{
lean_object* v_val_972_; lean_object* v___x_974_; 
lean_dec(v_fvarId_957_);
v_val_972_ = lean_ctor_get(v_a_964_, 0);
lean_inc(v_val_972_);
lean_dec_ref_known(v_a_964_, 1);
if (v_isShared_967_ == 0)
{
lean_ctor_set(v___x_966_, 0, v_val_972_);
v___x_974_ = v___x_966_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v_val_972_);
v___x_974_ = v_reuseFailAlloc_975_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
return v___x_974_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getLetDecl___boxed(lean_object* v_pu_977_, lean_object* v_fvarId_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_){
_start:
{
uint8_t v_pu_boxed_984_; lean_object* v_res_985_; 
v_pu_boxed_984_ = lean_unbox(v_pu_977_);
v_res_985_ = l_Lean_Compiler_LCNF_getLetDecl(v_pu_boxed_984_, v_fvarId_978_, v_a_979_, v_a_980_, v_a_981_, v_a_982_);
lean_dec(v_a_982_);
lean_dec_ref(v_a_981_);
lean_dec(v_a_980_);
lean_dec_ref(v_a_979_);
return v_res_985_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getFunDecl___closed__1(void){
_start:
{
lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_987_ = ((lean_object*)(l_Lean_Compiler_LCNF_getFunDecl___closed__0));
v___x_988_ = l_Lean_stringToMessageData(v___x_987_);
return v___x_988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getFunDecl(uint8_t v_pu_989_, lean_object* v_fvarId_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_){
_start:
{
lean_object* v___x_996_; lean_object* v_a_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1009_; 
v___x_996_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_989_, v_fvarId_990_, v_a_992_);
v_a_997_ = lean_ctor_get(v___x_996_, 0);
v_isSharedCheck_1009_ = !lean_is_exclusive(v___x_996_);
if (v_isSharedCheck_1009_ == 0)
{
v___x_999_ = v___x_996_;
v_isShared_1000_ = v_isSharedCheck_1009_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_a_997_);
lean_dec(v___x_996_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1009_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
if (lean_obj_tag(v_a_997_) == 0)
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; 
lean_del_object(v___x_999_);
v___x_1001_ = lean_obj_once(&l_Lean_Compiler_LCNF_getFunDecl___closed__1, &l_Lean_Compiler_LCNF_getFunDecl___closed__1_once, _init_l_Lean_Compiler_LCNF_getFunDecl___closed__1);
v___x_1002_ = l_Lean_MessageData_ofName(v_fvarId_990_);
v___x_1003_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1001_);
lean_ctor_set(v___x_1003_, 1, v___x_1002_);
v___x_1004_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_1003_, v_a_991_, v_a_992_, v_a_993_, v_a_994_);
return v___x_1004_;
}
else
{
lean_object* v_val_1005_; lean_object* v___x_1007_; 
lean_dec(v_fvarId_990_);
v_val_1005_ = lean_ctor_get(v_a_997_, 0);
lean_inc(v_val_1005_);
lean_dec_ref_known(v_a_997_, 1);
if (v_isShared_1000_ == 0)
{
lean_ctor_set(v___x_999_, 0, v_val_1005_);
v___x_1007_ = v___x_999_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v_val_1005_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getFunDecl___boxed(lean_object* v_pu_1010_, lean_object* v_fvarId_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_){
_start:
{
uint8_t v_pu_boxed_1017_; lean_object* v_res_1018_; 
v_pu_boxed_1017_ = lean_unbox(v_pu_1010_);
v_res_1018_ = l_Lean_Compiler_LCNF_getFunDecl(v_pu_boxed_1017_, v_fvarId_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
lean_dec(v_a_1015_);
lean_dec_ref(v_a_1014_);
lean_dec(v_a_1013_);
lean_dec_ref(v_a_1012_);
return v_res_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___redArg(lean_object* v_f_1019_, lean_object* v_a_1020_){
_start:
{
lean_object* v___x_1022_; lean_object* v_lctx_1023_; lean_object* v_nextIdx_1024_; lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1035_; 
v___x_1022_ = lean_st_ref_take(v_a_1020_);
v_lctx_1023_ = lean_ctor_get(v___x_1022_, 0);
v_nextIdx_1024_ = lean_ctor_get(v___x_1022_, 1);
v_isSharedCheck_1035_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1026_ = v___x_1022_;
v_isShared_1027_ = v_isSharedCheck_1035_;
goto v_resetjp_1025_;
}
else
{
lean_inc(v_nextIdx_1024_);
lean_inc(v_lctx_1023_);
lean_dec(v___x_1022_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1035_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1031_; 
v___x_1028_ = lean_box(0);
v___x_1029_ = lean_apply_1(v_f_1019_, v_lctx_1023_);
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 0, v___x_1029_);
v___x_1031_ = v___x_1026_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v___x_1029_);
lean_ctor_set(v_reuseFailAlloc_1034_, 1, v_nextIdx_1024_);
v___x_1031_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
lean_object* v___x_1032_; lean_object* v___x_1033_; 
v___x_1032_ = lean_st_ref_put(v_a_1020_, v___x_1031_);
v___x_1033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1028_);
return v___x_1033_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___redArg___boxed(lean_object* v_f_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_){
_start:
{
lean_object* v_res_1039_; 
v_res_1039_ = l_Lean_Compiler_LCNF_modifyLCtx___redArg(v_f_1036_, v_a_1037_);
lean_dec(v_a_1037_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx(lean_object* v_f_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_){
_start:
{
lean_object* v___x_1046_; lean_object* v_lctx_1047_; lean_object* v_nextIdx_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1059_; 
v___x_1046_ = lean_st_ref_take(v_a_1042_);
v_lctx_1047_ = lean_ctor_get(v___x_1046_, 0);
v_nextIdx_1048_ = lean_ctor_get(v___x_1046_, 1);
v_isSharedCheck_1059_ = !lean_is_exclusive(v___x_1046_);
if (v_isSharedCheck_1059_ == 0)
{
v___x_1050_ = v___x_1046_;
v_isShared_1051_ = v_isSharedCheck_1059_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_nextIdx_1048_);
lean_inc(v_lctx_1047_);
lean_dec(v___x_1046_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1059_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1055_; 
v___x_1052_ = lean_box(0);
v___x_1053_ = lean_apply_1(v_f_1040_, v_lctx_1047_);
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 0, v___x_1053_);
v___x_1055_ = v___x_1050_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v___x_1053_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v_nextIdx_1048_);
v___x_1055_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
lean_object* v___x_1056_; lean_object* v___x_1057_; 
v___x_1056_ = lean_st_ref_put(v_a_1042_, v___x_1055_);
v___x_1057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1057_, 0, v___x_1052_);
return v___x_1057_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___boxed(lean_object* v_f_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_){
_start:
{
lean_object* v_res_1066_; 
v_res_1066_ = l_Lean_Compiler_LCNF_modifyLCtx(v_f_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_);
lean_dec(v_a_1064_);
lean_dec_ref(v_a_1063_);
lean_dec(v_a_1062_);
lean_dec_ref(v_a_1061_);
return v_res_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t v_pu_1067_, lean_object* v_decl_1068_, lean_object* v_a_1069_){
_start:
{
lean_object* v___x_1071_; lean_object* v_lctx_1072_; lean_object* v_nextIdx_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1084_; 
v___x_1071_ = lean_st_ref_take(v_a_1069_);
v_lctx_1072_ = lean_ctor_get(v___x_1071_, 0);
v_nextIdx_1073_ = lean_ctor_get(v___x_1071_, 1);
v_isSharedCheck_1084_ = !lean_is_exclusive(v___x_1071_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1075_ = v___x_1071_;
v_isShared_1076_ = v_isSharedCheck_1084_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_nextIdx_1073_);
lean_inc(v_lctx_1072_);
lean_dec(v___x_1071_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1084_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1080_; 
v___x_1077_ = lean_box(0);
v___x_1078_ = l_Lean_Compiler_LCNF_LCtx_eraseLetDecl(v_pu_1067_, v_lctx_1072_, v_decl_1068_);
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 0, v___x_1078_);
v___x_1080_ = v___x_1075_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v___x_1078_);
lean_ctor_set(v_reuseFailAlloc_1083_, 1, v_nextIdx_1073_);
v___x_1080_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1081_ = lean_st_ref_put(v_a_1069_, v___x_1080_);
v___x_1082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1082_, 0, v___x_1077_);
return v___x_1082_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___redArg___boxed(lean_object* v_pu_1085_, lean_object* v_decl_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_){
_start:
{
uint8_t v_pu_boxed_1089_; lean_object* v_res_1090_; 
v_pu_boxed_1089_ = lean_unbox(v_pu_1085_);
v_res_1090_ = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_boxed_1089_, v_decl_1086_, v_a_1087_);
lean_dec(v_a_1087_);
lean_dec_ref(v_decl_1086_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl(uint8_t v_pu_1091_, lean_object* v_decl_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_){
_start:
{
lean_object* v___x_1098_; 
v___x_1098_ = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_1091_, v_decl_1092_, v_a_1094_);
return v___x_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___boxed(lean_object* v_pu_1099_, lean_object* v_decl_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
uint8_t v_pu_boxed_1106_; lean_object* v_res_1107_; 
v_pu_boxed_1106_ = lean_unbox(v_pu_1099_);
v_res_1107_ = l_Lean_Compiler_LCNF_eraseLetDecl(v_pu_boxed_1106_, v_decl_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_);
lean_dec(v_a_1104_);
lean_dec_ref(v_a_1103_);
lean_dec(v_a_1102_);
lean_dec_ref(v_a_1101_);
lean_dec_ref(v_decl_1100_);
return v_res_1107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t v_pu_1108_, lean_object* v_decl_1109_, uint8_t v_recursive_1110_, lean_object* v_a_1111_){
_start:
{
lean_object* v___x_1113_; lean_object* v_lctx_1114_; lean_object* v_nextIdx_1115_; lean_object* v___x_1117_; uint8_t v_isShared_1118_; uint8_t v_isSharedCheck_1126_; 
v___x_1113_ = lean_st_ref_take(v_a_1111_);
v_lctx_1114_ = lean_ctor_get(v___x_1113_, 0);
v_nextIdx_1115_ = lean_ctor_get(v___x_1113_, 1);
v_isSharedCheck_1126_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1117_ = v___x_1113_;
v_isShared_1118_ = v_isSharedCheck_1126_;
goto v_resetjp_1116_;
}
else
{
lean_inc(v_nextIdx_1115_);
lean_inc(v_lctx_1114_);
lean_dec(v___x_1113_);
v___x_1117_ = lean_box(0);
v_isShared_1118_ = v_isSharedCheck_1126_;
goto v_resetjp_1116_;
}
v_resetjp_1116_:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1122_; 
v___x_1119_ = lean_box(0);
v___x_1120_ = l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(v_pu_1108_, v_lctx_1114_, v_decl_1109_, v_recursive_1110_);
if (v_isShared_1118_ == 0)
{
lean_ctor_set(v___x_1117_, 0, v___x_1120_);
v___x_1122_ = v___x_1117_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v___x_1120_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_nextIdx_1115_);
v___x_1122_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1123_ = lean_st_ref_put(v_a_1111_, v___x_1122_);
v___x_1124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1124_, 0, v___x_1119_);
return v___x_1124_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___redArg___boxed(lean_object* v_pu_1127_, lean_object* v_decl_1128_, lean_object* v_recursive_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_){
_start:
{
uint8_t v_pu_boxed_1132_; uint8_t v_recursive_boxed_1133_; lean_object* v_res_1134_; 
v_pu_boxed_1132_ = lean_unbox(v_pu_1127_);
v_recursive_boxed_1133_ = lean_unbox(v_recursive_1129_);
v_res_1134_ = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_boxed_1132_, v_decl_1128_, v_recursive_boxed_1133_, v_a_1130_);
lean_dec(v_a_1130_);
lean_dec_ref(v_decl_1128_);
return v_res_1134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl(uint8_t v_pu_1135_, lean_object* v_decl_1136_, uint8_t v_recursive_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_){
_start:
{
lean_object* v___x_1143_; 
v___x_1143_ = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_1135_, v_decl_1136_, v_recursive_1137_, v_a_1139_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___boxed(lean_object* v_pu_1144_, lean_object* v_decl_1145_, lean_object* v_recursive_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_){
_start:
{
uint8_t v_pu_boxed_1152_; uint8_t v_recursive_boxed_1153_; lean_object* v_res_1154_; 
v_pu_boxed_1152_ = lean_unbox(v_pu_1144_);
v_recursive_boxed_1153_ = lean_unbox(v_recursive_1146_);
v_res_1154_ = l_Lean_Compiler_LCNF_eraseFunDecl(v_pu_boxed_1152_, v_decl_1145_, v_recursive_boxed_1153_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_);
lean_dec(v_a_1150_);
lean_dec_ref(v_a_1149_);
lean_dec(v_a_1148_);
lean_dec_ref(v_a_1147_);
lean_dec_ref(v_decl_1145_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t v_pu_1155_, lean_object* v_code_1156_, lean_object* v_a_1157_){
_start:
{
lean_object* v___x_1159_; lean_object* v_lctx_1160_; lean_object* v_nextIdx_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1172_; 
v___x_1159_ = lean_st_ref_take(v_a_1157_);
v_lctx_1160_ = lean_ctor_get(v___x_1159_, 0);
v_nextIdx_1161_ = lean_ctor_get(v___x_1159_, 1);
v_isSharedCheck_1172_ = !lean_is_exclusive(v___x_1159_);
if (v_isSharedCheck_1172_ == 0)
{
v___x_1163_ = v___x_1159_;
v_isShared_1164_ = v_isSharedCheck_1172_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_nextIdx_1161_);
lean_inc(v_lctx_1160_);
lean_dec(v___x_1159_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1172_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1168_; 
v___x_1165_ = lean_box(0);
v___x_1166_ = l_Lean_Compiler_LCNF_LCtx_eraseCode(v_pu_1155_, v_code_1156_, v_lctx_1160_);
if (v_isShared_1164_ == 0)
{
lean_ctor_set(v___x_1163_, 0, v___x_1166_);
v___x_1168_ = v___x_1163_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1171_; 
v_reuseFailAlloc_1171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1171_, 0, v___x_1166_);
lean_ctor_set(v_reuseFailAlloc_1171_, 1, v_nextIdx_1161_);
v___x_1168_ = v_reuseFailAlloc_1171_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1169_ = lean_st_ref_put(v_a_1157_, v___x_1168_);
v___x_1170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1165_);
return v___x_1170_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg___boxed(lean_object* v_pu_1173_, lean_object* v_code_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_){
_start:
{
uint8_t v_pu_boxed_1177_; lean_object* v_res_1178_; 
v_pu_boxed_1177_ = lean_unbox(v_pu_1173_);
v_res_1178_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v_pu_boxed_1177_, v_code_1174_, v_a_1175_);
lean_dec(v_a_1175_);
lean_dec_ref(v_code_1174_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode(uint8_t v_pu_1179_, lean_object* v_code_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_){
_start:
{
lean_object* v___x_1186_; 
v___x_1186_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v_pu_1179_, v_code_1180_, v_a_1182_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___boxed(lean_object* v_pu_1187_, lean_object* v_code_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_){
_start:
{
uint8_t v_pu_boxed_1194_; lean_object* v_res_1195_; 
v_pu_boxed_1194_ = lean_unbox(v_pu_1187_);
v_res_1195_ = l_Lean_Compiler_LCNF_eraseCode(v_pu_boxed_1194_, v_code_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_);
lean_dec(v_a_1192_);
lean_dec_ref(v_a_1191_);
lean_dec(v_a_1190_);
lean_dec_ref(v_a_1189_);
lean_dec_ref(v_code_1188_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t v_pu_1196_, lean_object* v_param_1197_, lean_object* v_a_1198_){
_start:
{
lean_object* v___x_1200_; lean_object* v_lctx_1201_; lean_object* v_nextIdx_1202_; lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1213_; 
v___x_1200_ = lean_st_ref_take(v_a_1198_);
v_lctx_1201_ = lean_ctor_get(v___x_1200_, 0);
v_nextIdx_1202_ = lean_ctor_get(v___x_1200_, 1);
v_isSharedCheck_1213_ = !lean_is_exclusive(v___x_1200_);
if (v_isSharedCheck_1213_ == 0)
{
v___x_1204_ = v___x_1200_;
v_isShared_1205_ = v_isSharedCheck_1213_;
goto v_resetjp_1203_;
}
else
{
lean_inc(v_nextIdx_1202_);
lean_inc(v_lctx_1201_);
lean_dec(v___x_1200_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1213_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1209_; 
v___x_1206_ = lean_box(0);
v___x_1207_ = l_Lean_Compiler_LCNF_LCtx_eraseParam(v_pu_1196_, v_lctx_1201_, v_param_1197_);
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 0, v___x_1207_);
v___x_1209_ = v___x_1204_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v___x_1207_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v_nextIdx_1202_);
v___x_1209_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1210_ = lean_st_ref_put(v_a_1198_, v___x_1209_);
v___x_1211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1206_);
return v___x_1211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg___boxed(lean_object* v_pu_1214_, lean_object* v_param_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_){
_start:
{
uint8_t v_pu_boxed_1218_; lean_object* v_res_1219_; 
v_pu_boxed_1218_ = lean_unbox(v_pu_1214_);
v_res_1219_ = l_Lean_Compiler_LCNF_eraseParam___redArg(v_pu_boxed_1218_, v_param_1215_, v_a_1216_);
lean_dec(v_a_1216_);
lean_dec_ref(v_param_1215_);
return v_res_1219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam(uint8_t v_pu_1220_, lean_object* v_param_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_){
_start:
{
lean_object* v___x_1227_; 
v___x_1227_ = l_Lean_Compiler_LCNF_eraseParam___redArg(v_pu_1220_, v_param_1221_, v_a_1223_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___boxed(lean_object* v_pu_1228_, lean_object* v_param_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_){
_start:
{
uint8_t v_pu_boxed_1235_; lean_object* v_res_1236_; 
v_pu_boxed_1235_ = lean_unbox(v_pu_1228_);
v_res_1236_ = l_Lean_Compiler_LCNF_eraseParam(v_pu_boxed_1235_, v_param_1229_, v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_);
lean_dec(v_a_1233_);
lean_dec_ref(v_a_1232_);
lean_dec(v_a_1231_);
lean_dec_ref(v_a_1230_);
lean_dec_ref(v_param_1229_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t v_pu_1237_, lean_object* v_params_1238_, lean_object* v_a_1239_){
_start:
{
lean_object* v___x_1241_; lean_object* v_lctx_1242_; lean_object* v_nextIdx_1243_; lean_object* v___x_1245_; uint8_t v_isShared_1246_; uint8_t v_isSharedCheck_1254_; 
v___x_1241_ = lean_st_ref_take(v_a_1239_);
v_lctx_1242_ = lean_ctor_get(v___x_1241_, 0);
v_nextIdx_1243_ = lean_ctor_get(v___x_1241_, 1);
v_isSharedCheck_1254_ = !lean_is_exclusive(v___x_1241_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1245_ = v___x_1241_;
v_isShared_1246_ = v_isSharedCheck_1254_;
goto v_resetjp_1244_;
}
else
{
lean_inc(v_nextIdx_1243_);
lean_inc(v_lctx_1242_);
lean_dec(v___x_1241_);
v___x_1245_ = lean_box(0);
v_isShared_1246_ = v_isSharedCheck_1254_;
goto v_resetjp_1244_;
}
v_resetjp_1244_:
{
lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1250_; 
v___x_1247_ = lean_box(0);
v___x_1248_ = l_Lean_Compiler_LCNF_LCtx_eraseParams(v_pu_1237_, v_lctx_1242_, v_params_1238_);
if (v_isShared_1246_ == 0)
{
lean_ctor_set(v___x_1245_, 0, v___x_1248_);
v___x_1250_ = v___x_1245_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v___x_1248_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v_nextIdx_1243_);
v___x_1250_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1251_ = lean_st_ref_put(v_a_1239_, v___x_1250_);
v___x_1252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1252_, 0, v___x_1247_);
return v___x_1252_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___redArg___boxed(lean_object* v_pu_1255_, lean_object* v_params_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_){
_start:
{
uint8_t v_pu_boxed_1259_; lean_object* v_res_1260_; 
v_pu_boxed_1259_ = lean_unbox(v_pu_1255_);
v_res_1260_ = l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_boxed_1259_, v_params_1256_, v_a_1257_);
lean_dec(v_a_1257_);
lean_dec_ref(v_params_1256_);
return v_res_1260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams(uint8_t v_pu_1261_, lean_object* v_params_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_){
_start:
{
lean_object* v___x_1268_; 
v___x_1268_ = l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_1261_, v_params_1262_, v_a_1264_);
return v___x_1268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___boxed(lean_object* v_pu_1269_, lean_object* v_params_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_){
_start:
{
uint8_t v_pu_boxed_1276_; lean_object* v_res_1277_; 
v_pu_boxed_1276_ = lean_unbox(v_pu_1269_);
v_res_1277_ = l_Lean_Compiler_LCNF_eraseParams(v_pu_boxed_1276_, v_params_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_);
lean_dec(v_a_1274_);
lean_dec_ref(v_a_1273_);
lean_dec(v_a_1272_);
lean_dec_ref(v_a_1271_);
lean_dec_ref(v_params_1270_);
return v_res_1277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(uint8_t v_pu_1278_, lean_object* v_decl_1279_, lean_object* v_a_1280_){
_start:
{
switch(lean_obj_tag(v_decl_1279_))
{
case 0:
{
lean_object* v_decl_1282_; lean_object* v___x_1283_; 
v_decl_1282_ = lean_ctor_get(v_decl_1279_, 0);
v___x_1283_ = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_1278_, v_decl_1282_, v_a_1280_);
return v___x_1283_;
}
case 1:
{
lean_object* v_decl_1284_; uint8_t v___x_1285_; lean_object* v___x_1286_; 
v_decl_1284_ = lean_ctor_get(v_decl_1279_, 0);
v___x_1285_ = 1;
v___x_1286_ = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_1278_, v_decl_1284_, v___x_1285_, v_a_1280_);
return v___x_1286_;
}
case 2:
{
lean_object* v_decl_1287_; uint8_t v___x_1288_; lean_object* v___x_1289_; 
v_decl_1287_ = lean_ctor_get(v_decl_1279_, 0);
v___x_1288_ = 1;
v___x_1289_ = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_1278_, v_decl_1287_, v___x_1288_, v_a_1280_);
return v___x_1289_;
}
default: 
{
lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1290_ = lean_box(0);
v___x_1291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1291_, 0, v___x_1290_);
return v___x_1291_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___redArg___boxed(lean_object* v_pu_1292_, lean_object* v_decl_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_){
_start:
{
uint8_t v_pu_boxed_1296_; lean_object* v_res_1297_; 
v_pu_boxed_1296_ = lean_unbox(v_pu_1292_);
v_res_1297_ = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v_pu_boxed_1296_, v_decl_1293_, v_a_1294_);
lean_dec(v_a_1294_);
lean_dec_ref(v_decl_1293_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl(uint8_t v_pu_1298_, lean_object* v_decl_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_){
_start:
{
lean_object* v___x_1305_; 
v___x_1305_ = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v_pu_1298_, v_decl_1299_, v_a_1301_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___boxed(lean_object* v_pu_1306_, lean_object* v_decl_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_){
_start:
{
uint8_t v_pu_boxed_1313_; lean_object* v_res_1314_; 
v_pu_boxed_1313_ = lean_unbox(v_pu_1306_);
v_res_1314_ = l_Lean_Compiler_LCNF_eraseCodeDecl(v_pu_boxed_1313_, v_decl_1307_, v_a_1308_, v_a_1309_, v_a_1310_, v_a_1311_);
lean_dec(v_a_1311_);
lean_dec_ref(v_a_1310_);
lean_dec(v_a_1309_);
lean_dec_ref(v_a_1308_);
lean_dec_ref(v_decl_1307_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(uint8_t v_pu_1315_, lean_object* v_as_1316_, size_t v_i_1317_, size_t v_stop_1318_, lean_object* v_b_1319_, lean_object* v___y_1320_){
_start:
{
uint8_t v___x_1322_; 
v___x_1322_ = lean_usize_dec_eq(v_i_1317_, v_stop_1318_);
if (v___x_1322_ == 0)
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = lean_array_uget_borrowed(v_as_1316_, v_i_1317_);
v___x_1324_ = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v_pu_1315_, v___x_1323_, v___y_1320_);
if (lean_obj_tag(v___x_1324_) == 0)
{
lean_object* v_a_1325_; size_t v___x_1326_; size_t v___x_1327_; 
v_a_1325_ = lean_ctor_get(v___x_1324_, 0);
lean_inc(v_a_1325_);
lean_dec_ref_known(v___x_1324_, 1);
v___x_1326_ = ((size_t)1ULL);
v___x_1327_ = lean_usize_add(v_i_1317_, v___x_1326_);
v_i_1317_ = v___x_1327_;
v_b_1319_ = v_a_1325_;
goto _start;
}
else
{
return v___x_1324_;
}
}
else
{
lean_object* v___x_1329_; 
v___x_1329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1329_, 0, v_b_1319_);
return v___x_1329_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg___boxed(lean_object* v_pu_1330_, lean_object* v_as_1331_, lean_object* v_i_1332_, lean_object* v_stop_1333_, lean_object* v_b_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_){
_start:
{
uint8_t v_pu_boxed_1337_; size_t v_i_boxed_1338_; size_t v_stop_boxed_1339_; lean_object* v_res_1340_; 
v_pu_boxed_1337_ = lean_unbox(v_pu_1330_);
v_i_boxed_1338_ = lean_unbox_usize(v_i_1332_);
lean_dec(v_i_1332_);
v_stop_boxed_1339_ = lean_unbox_usize(v_stop_1333_);
lean_dec(v_stop_1333_);
v_res_1340_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(v_pu_boxed_1337_, v_as_1331_, v_i_boxed_1338_, v_stop_boxed_1339_, v_b_1334_, v___y_1335_);
lean_dec(v___y_1335_);
lean_dec_ref(v_as_1331_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecls(uint8_t v_pu_1341_, lean_object* v_decls_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; uint8_t v___x_1351_; 
v___x_1348_ = lean_unsigned_to_nat(0u);
v___x_1349_ = lean_array_get_size(v_decls_1342_);
v___x_1350_ = lean_box(0);
v___x_1351_ = lean_nat_dec_lt(v___x_1348_, v___x_1349_);
if (v___x_1351_ == 0)
{
lean_object* v___x_1352_; 
v___x_1352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1350_);
return v___x_1352_;
}
else
{
size_t v___x_1353_; size_t v___x_1354_; lean_object* v___x_1355_; 
v___x_1353_ = ((size_t)0ULL);
v___x_1354_ = lean_usize_of_nat(v___x_1349_);
v___x_1355_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(v_pu_1341_, v_decls_1342_, v___x_1353_, v___x_1354_, v___x_1350_, v_a_1344_);
return v___x_1355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecls___boxed(lean_object* v_pu_1356_, lean_object* v_decls_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_){
_start:
{
uint8_t v_pu_boxed_1363_; lean_object* v_res_1364_; 
v_pu_boxed_1363_ = lean_unbox(v_pu_1356_);
v_res_1364_ = l_Lean_Compiler_LCNF_eraseCodeDecls(v_pu_boxed_1363_, v_decls_1357_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_);
lean_dec(v_a_1361_);
lean_dec_ref(v_a_1360_);
lean_dec(v_a_1359_);
lean_dec_ref(v_a_1358_);
lean_dec_ref(v_decls_1357_);
return v_res_1364_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0(uint8_t v_pu_1365_, lean_object* v_as_1366_, size_t v_i_1367_, size_t v_stop_1368_, lean_object* v_b_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v___x_1375_; 
v___x_1375_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(v_pu_1365_, v_as_1366_, v_i_1367_, v_stop_1368_, v_b_1369_, v___y_1371_);
return v___x_1375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___boxed(lean_object* v_pu_1376_, lean_object* v_as_1377_, lean_object* v_i_1378_, lean_object* v_stop_1379_, lean_object* v_b_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_){
_start:
{
uint8_t v_pu_boxed_1386_; size_t v_i_boxed_1387_; size_t v_stop_boxed_1388_; lean_object* v_res_1389_; 
v_pu_boxed_1386_ = lean_unbox(v_pu_1376_);
v_i_boxed_1387_ = lean_unbox_usize(v_i_1378_);
lean_dec(v_i_1378_);
v_stop_boxed_1388_ = lean_unbox_usize(v_stop_1379_);
lean_dec(v_stop_1379_);
v_res_1389_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0(v_pu_boxed_1386_, v_as_1377_, v_i_boxed_1387_, v_stop_boxed_1388_, v_b_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_);
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
lean_dec(v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec_ref(v_as_1377_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(lean_object* v_f_1390_, lean_object* v_v_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
if (lean_obj_tag(v_v_1391_) == 0)
{
lean_object* v_code_1397_; lean_object* v___x_1398_; 
v_code_1397_ = lean_ctor_get(v_v_1391_, 0);
lean_inc_ref(v_code_1397_);
lean_dec_ref_known(v_v_1391_, 1);
lean_inc(v___y_1395_);
lean_inc_ref(v___y_1394_);
lean_inc(v___y_1393_);
lean_inc_ref(v___y_1392_);
v___x_1398_ = lean_apply_6(v_f_1390_, v_code_1397_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, lean_box(0));
return v___x_1398_;
}
else
{
lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1406_; 
lean_dec_ref(v_f_1390_);
v_isSharedCheck_1406_ = !lean_is_exclusive(v_v_1391_);
if (v_isSharedCheck_1406_ == 0)
{
lean_object* v_unused_1407_; 
v_unused_1407_ = lean_ctor_get(v_v_1391_, 0);
lean_dec(v_unused_1407_);
v___x_1400_ = v_v_1391_;
v_isShared_1401_ = v_isSharedCheck_1406_;
goto v_resetjp_1399_;
}
else
{
lean_dec(v_v_1391_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1406_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
lean_object* v___x_1402_; lean_object* v___x_1404_; 
v___x_1402_ = lean_box(0);
if (v_isShared_1401_ == 0)
{
lean_ctor_set_tag(v___x_1400_, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1402_);
v___x_1404_ = v___x_1400_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v___x_1402_);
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
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg___boxed(lean_object* v_f_1408_, lean_object* v_v_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_){
_start:
{
lean_object* v_res_1415_; 
v_res_1415_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(v_f_1408_, v_v_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_);
lean_dec(v___y_1413_);
lean_dec_ref(v___y_1412_);
lean_dec(v___y_1411_);
lean_dec_ref(v___y_1410_);
return v_res_1415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0(uint8_t v_pu_1416_, lean_object* v_f_1417_, lean_object* v_v_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
lean_object* v___x_1424_; 
v___x_1424_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(v_f_1417_, v_v_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___boxed(lean_object* v_pu_1425_, lean_object* v_f_1426_, lean_object* v_v_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_){
_start:
{
uint8_t v_pu_boxed_1433_; lean_object* v_res_1434_; 
v_pu_boxed_1433_ = lean_unbox(v_pu_1425_);
v_res_1434_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0(v_pu_boxed_1433_, v_f_1426_, v_v_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseDecl(uint8_t v_pu_1435_, lean_object* v_decl_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v_toSignature_1442_; lean_object* v_value_1443_; lean_object* v_params_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; 
v_toSignature_1442_ = lean_ctor_get(v_decl_1436_, 0);
lean_inc_ref(v_toSignature_1442_);
v_value_1443_ = lean_ctor_get(v_decl_1436_, 1);
lean_inc_ref(v_value_1443_);
lean_dec_ref(v_decl_1436_);
v_params_1444_ = lean_ctor_get(v_toSignature_1442_, 3);
lean_inc_ref(v_params_1444_);
lean_dec_ref(v_toSignature_1442_);
v___x_1445_ = l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_1435_, v_params_1444_, v_a_1438_);
lean_dec_ref(v_params_1444_);
lean_dec_ref(v___x_1445_);
v___x_1446_ = lean_box(v_pu_1435_);
v___x_1447_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_eraseCode___boxed), 7, 1);
lean_closure_set(v___x_1447_, 0, v___x_1446_);
v___x_1448_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(v___x_1447_, v_value_1443_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseDecl___boxed(lean_object* v_pu_1449_, lean_object* v_decl_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_){
_start:
{
uint8_t v_pu_boxed_1456_; lean_object* v_res_1457_; 
v_pu_boxed_1456_ = lean_unbox(v_pu_1449_);
v_res_1457_ = l_Lean_Compiler_LCNF_eraseDecl(v_pu_boxed_1456_, v_decl_1450_, v_a_1451_, v_a_1452_, v_a_1453_, v_a_1454_);
lean_dec(v_a_1454_);
lean_dec_ref(v_a_1453_);
lean_dec(v_a_1452_);
lean_dec_ref(v_a_1451_);
return v_res_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_erase(uint8_t v_pu_1458_, lean_object* v_decl_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_Lean_Compiler_LCNF_eraseDecl(v_pu_1458_, v_decl_1459_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_erase___boxed(lean_object* v_pu_1466_, lean_object* v_decl_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_){
_start:
{
uint8_t v_pu_boxed_1473_; lean_object* v_res_1474_; 
v_pu_boxed_1473_ = lean_unbox(v_pu_1466_);
v_res_1474_ = l_Lean_Compiler_LCNF_Decl_erase(v_pu_boxed_1473_, v_decl_1467_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_);
lean_dec(v_a_1471_);
lean_dec_ref(v_a_1470_);
lean_dec(v_a_1469_);
lean_dec_ref(v_a_1468_);
return v_res_1474_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go_spec__1(lean_object* v_msg_1475_){
_start:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1476_ = l_Lean_instInhabitedExpr;
v___x_1477_ = lean_panic_fn_borrowed(v___x_1476_, v_msg_1475_);
return v___x_1477_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3(void){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; 
v___x_1481_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__2));
v___x_1482_ = lean_unsigned_to_nat(20u);
v___x_1483_ = lean_unsigned_to_nat(215u);
v___x_1484_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__1));
v___x_1485_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__0));
v___x_1486_ = l_mkPanicMessageWithDecl(v___x_1485_, v___x_1484_, v___x_1483_, v___x_1482_, v___x_1481_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(uint8_t v_pu_1487_, lean_object* v_s_1488_, uint8_t v_translator_1489_, lean_object* v_e_1490_){
_start:
{
uint8_t v___x_1491_; 
v___x_1491_ = l_Lean_Expr_hasFVar(v_e_1490_);
if (v___x_1491_ == 0)
{
return v_e_1490_;
}
else
{
switch(lean_obj_tag(v_e_1490_))
{
case 1:
{
lean_object* v_fvarId_1492_; lean_object* v___x_1493_; 
v_fvarId_1492_ = lean_ctor_get(v_e_1490_, 0);
v___x_1493_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_s_1488_, v_fvarId_1492_);
if (lean_obj_tag(v___x_1493_) == 0)
{
return v_e_1490_;
}
else
{
lean_object* v_val_1494_; 
lean_dec_ref_known(v_e_1490_, 1);
v_val_1494_ = lean_ctor_get(v___x_1493_, 0);
lean_inc(v_val_1494_);
lean_dec_ref_known(v___x_1493_, 1);
switch(lean_obj_tag(v_val_1494_))
{
case 0:
{
lean_object* v___x_1495_; 
v___x_1495_ = l_Lean_Compiler_LCNF_erasedExpr;
return v___x_1495_;
}
case 1:
{
if (v_translator_1489_ == 0)
{
lean_object* v_fvarId_1496_; lean_object* v___x_1497_; 
v_fvarId_1496_ = lean_ctor_get(v_val_1494_, 0);
lean_inc(v_fvarId_1496_);
lean_dec_ref_known(v_val_1494_, 1);
v___x_1497_ = l_Lean_Expr_fvar___override(v_fvarId_1496_);
v_e_1490_ = v___x_1497_;
goto _start;
}
else
{
lean_object* v_fvarId_1499_; lean_object* v___x_1500_; 
v_fvarId_1499_ = lean_ctor_get(v_val_1494_, 0);
lean_inc(v_fvarId_1499_);
lean_dec_ref_known(v_val_1494_, 1);
v___x_1500_ = l_Lean_Expr_fvar___override(v_fvarId_1499_);
return v___x_1500_;
}
}
default: 
{
if (v_translator_1489_ == 0)
{
lean_object* v_expr_1501_; 
v_expr_1501_ = lean_ctor_get(v_val_1494_, 0);
lean_inc_ref(v_expr_1501_);
lean_dec_ref_known(v_val_1494_, 1);
v_e_1490_ = v_expr_1501_;
goto _start;
}
else
{
lean_object* v_expr_1503_; 
v_expr_1503_ = lean_ctor_get(v_val_1494_, 0);
lean_inc_ref(v_expr_1503_);
lean_dec_ref_known(v_val_1494_, 1);
return v_expr_1503_;
}
}
}
}
}
case 5:
{
lean_object* v_fn_1504_; lean_object* v_arg_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; size_t v___x_1508_; size_t v___x_1509_; uint8_t v___x_1510_; 
v_fn_1504_ = lean_ctor_get(v_e_1490_, 0);
v_arg_1505_ = lean_ctor_get(v_e_1490_, 1);
lean_inc_ref(v_fn_1504_);
v___x_1506_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(v_pu_1487_, v_s_1488_, v_translator_1489_, v_fn_1504_);
lean_inc_ref(v_arg_1505_);
v___x_1507_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1487_, v_s_1488_, v_translator_1489_, v_arg_1505_);
v___x_1508_ = lean_ptr_addr(v_fn_1504_);
v___x_1509_ = lean_ptr_addr(v___x_1506_);
v___x_1510_ = lean_usize_dec_eq(v___x_1508_, v___x_1509_);
if (v___x_1510_ == 0)
{
lean_object* v___x_1511_; lean_object* v___x_1512_; 
lean_dec_ref_known(v_e_1490_, 2);
v___x_1511_ = l_Lean_Expr_app___override(v___x_1506_, v___x_1507_);
v___x_1512_ = l_Lean_Expr_headBeta(v___x_1511_);
return v___x_1512_;
}
else
{
size_t v___x_1513_; size_t v___x_1514_; uint8_t v___x_1515_; 
v___x_1513_ = lean_ptr_addr(v_arg_1505_);
v___x_1514_ = lean_ptr_addr(v___x_1507_);
v___x_1515_ = lean_usize_dec_eq(v___x_1513_, v___x_1514_);
if (v___x_1515_ == 0)
{
lean_object* v___x_1516_; lean_object* v___x_1517_; 
lean_dec_ref_known(v_e_1490_, 2);
v___x_1516_ = l_Lean_Expr_app___override(v___x_1506_, v___x_1507_);
v___x_1517_ = l_Lean_Expr_headBeta(v___x_1516_);
return v___x_1517_;
}
else
{
lean_object* v___x_1518_; 
lean_dec_ref(v___x_1507_);
lean_dec_ref(v___x_1506_);
v___x_1518_ = l_Lean_Expr_headBeta(v_e_1490_);
return v___x_1518_;
}
}
}
case 6:
{
lean_object* v_binderName_1519_; lean_object* v_binderType_1520_; lean_object* v_body_1521_; uint8_t v_binderInfo_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; size_t v___x_1525_; size_t v___x_1526_; uint8_t v___x_1527_; 
v_binderName_1519_ = lean_ctor_get(v_e_1490_, 0);
v_binderType_1520_ = lean_ctor_get(v_e_1490_, 1);
v_body_1521_ = lean_ctor_get(v_e_1490_, 2);
v_binderInfo_1522_ = lean_ctor_get_uint8(v_e_1490_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1520_);
v___x_1523_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1487_, v_s_1488_, v_translator_1489_, v_binderType_1520_);
lean_inc_ref(v_body_1521_);
v___x_1524_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1487_, v_s_1488_, v_translator_1489_, v_body_1521_);
v___x_1525_ = lean_ptr_addr(v_binderType_1520_);
v___x_1526_ = lean_ptr_addr(v___x_1523_);
v___x_1527_ = lean_usize_dec_eq(v___x_1525_, v___x_1526_);
if (v___x_1527_ == 0)
{
lean_object* v___x_1528_; 
lean_inc(v_binderName_1519_);
lean_dec_ref_known(v_e_1490_, 3);
v___x_1528_ = l_Lean_Expr_lam___override(v_binderName_1519_, v___x_1523_, v___x_1524_, v_binderInfo_1522_);
return v___x_1528_;
}
else
{
size_t v___x_1529_; size_t v___x_1530_; uint8_t v___x_1531_; 
v___x_1529_ = lean_ptr_addr(v_body_1521_);
v___x_1530_ = lean_ptr_addr(v___x_1524_);
v___x_1531_ = lean_usize_dec_eq(v___x_1529_, v___x_1530_);
if (v___x_1531_ == 0)
{
lean_object* v___x_1532_; 
lean_inc(v_binderName_1519_);
lean_dec_ref_known(v_e_1490_, 3);
v___x_1532_ = l_Lean_Expr_lam___override(v_binderName_1519_, v___x_1523_, v___x_1524_, v_binderInfo_1522_);
return v___x_1532_;
}
else
{
uint8_t v___x_1533_; 
v___x_1533_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1522_, v_binderInfo_1522_);
if (v___x_1533_ == 0)
{
lean_object* v___x_1534_; 
lean_inc(v_binderName_1519_);
lean_dec_ref_known(v_e_1490_, 3);
v___x_1534_ = l_Lean_Expr_lam___override(v_binderName_1519_, v___x_1523_, v___x_1524_, v_binderInfo_1522_);
return v___x_1534_;
}
else
{
lean_dec_ref(v___x_1524_);
lean_dec_ref(v___x_1523_);
return v_e_1490_;
}
}
}
}
case 7:
{
lean_object* v_binderName_1535_; lean_object* v_binderType_1536_; lean_object* v_body_1537_; uint8_t v_binderInfo_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; size_t v___x_1541_; size_t v___x_1542_; uint8_t v___x_1543_; 
v_binderName_1535_ = lean_ctor_get(v_e_1490_, 0);
v_binderType_1536_ = lean_ctor_get(v_e_1490_, 1);
v_body_1537_ = lean_ctor_get(v_e_1490_, 2);
v_binderInfo_1538_ = lean_ctor_get_uint8(v_e_1490_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1536_);
v___x_1539_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1487_, v_s_1488_, v_translator_1489_, v_binderType_1536_);
lean_inc_ref(v_body_1537_);
v___x_1540_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1487_, v_s_1488_, v_translator_1489_, v_body_1537_);
v___x_1541_ = lean_ptr_addr(v_binderType_1536_);
v___x_1542_ = lean_ptr_addr(v___x_1539_);
v___x_1543_ = lean_usize_dec_eq(v___x_1541_, v___x_1542_);
if (v___x_1543_ == 0)
{
lean_object* v___x_1544_; 
lean_inc(v_binderName_1535_);
lean_dec_ref_known(v_e_1490_, 3);
v___x_1544_ = l_Lean_Expr_forallE___override(v_binderName_1535_, v___x_1539_, v___x_1540_, v_binderInfo_1538_);
return v___x_1544_;
}
else
{
size_t v___x_1545_; size_t v___x_1546_; uint8_t v___x_1547_; 
v___x_1545_ = lean_ptr_addr(v_body_1537_);
v___x_1546_ = lean_ptr_addr(v___x_1540_);
v___x_1547_ = lean_usize_dec_eq(v___x_1545_, v___x_1546_);
if (v___x_1547_ == 0)
{
lean_object* v___x_1548_; 
lean_inc(v_binderName_1535_);
lean_dec_ref_known(v_e_1490_, 3);
v___x_1548_ = l_Lean_Expr_forallE___override(v_binderName_1535_, v___x_1539_, v___x_1540_, v_binderInfo_1538_);
return v___x_1548_;
}
else
{
uint8_t v___x_1549_; 
v___x_1549_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1538_, v_binderInfo_1538_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1550_; 
lean_inc(v_binderName_1535_);
lean_dec_ref_known(v_e_1490_, 3);
v___x_1550_ = l_Lean_Expr_forallE___override(v_binderName_1535_, v___x_1539_, v___x_1540_, v_binderInfo_1538_);
return v___x_1550_;
}
else
{
lean_dec_ref(v___x_1540_);
lean_dec_ref(v___x_1539_);
return v_e_1490_;
}
}
}
}
case 8:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; 
lean_dec_ref_known(v_e_1490_, 4);
v___x_1551_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3, &l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3);
v___x_1552_ = l_panic___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go_spec__1(v___x_1551_);
return v___x_1552_;
}
case 10:
{
lean_object* v_data_1553_; lean_object* v_expr_1554_; lean_object* v___x_1555_; size_t v___x_1556_; size_t v___x_1557_; uint8_t v___x_1558_; 
v_data_1553_ = lean_ctor_get(v_e_1490_, 0);
v_expr_1554_ = lean_ctor_get(v_e_1490_, 1);
lean_inc_ref(v_expr_1554_);
v___x_1555_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1487_, v_s_1488_, v_translator_1489_, v_expr_1554_);
v___x_1556_ = lean_ptr_addr(v_expr_1554_);
v___x_1557_ = lean_ptr_addr(v___x_1555_);
v___x_1558_ = lean_usize_dec_eq(v___x_1556_, v___x_1557_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; 
lean_inc(v_data_1553_);
lean_dec_ref_known(v_e_1490_, 2);
v___x_1559_ = l_Lean_Expr_mdata___override(v_data_1553_, v___x_1555_);
return v___x_1559_;
}
else
{
lean_dec_ref(v___x_1555_);
return v_e_1490_;
}
}
case 11:
{
lean_object* v_typeName_1560_; lean_object* v_idx_1561_; lean_object* v_struct_1562_; lean_object* v___x_1563_; size_t v___x_1564_; size_t v___x_1565_; uint8_t v___x_1566_; 
v_typeName_1560_ = lean_ctor_get(v_e_1490_, 0);
v_idx_1561_ = lean_ctor_get(v_e_1490_, 1);
v_struct_1562_ = lean_ctor_get(v_e_1490_, 2);
lean_inc_ref(v_struct_1562_);
v___x_1563_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1487_, v_s_1488_, v_translator_1489_, v_struct_1562_);
v___x_1564_ = lean_ptr_addr(v_struct_1562_);
v___x_1565_ = lean_ptr_addr(v___x_1563_);
v___x_1566_ = lean_usize_dec_eq(v___x_1564_, v___x_1565_);
if (v___x_1566_ == 0)
{
lean_object* v___x_1567_; 
lean_inc(v_idx_1561_);
lean_inc(v_typeName_1560_);
lean_dec_ref_known(v_e_1490_, 3);
v___x_1567_ = l_Lean_Expr_proj___override(v_typeName_1560_, v_idx_1561_, v___x_1563_);
return v___x_1567_;
}
else
{
lean_dec_ref(v___x_1563_);
return v_e_1490_;
}
}
default: 
{
return v_e_1490_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(uint8_t v_pu_1568_, lean_object* v_s_1569_, uint8_t v_translator_1570_, lean_object* v_e_1571_){
_start:
{
if (lean_obj_tag(v_e_1571_) == 5)
{
lean_object* v_fn_1572_; lean_object* v_arg_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; size_t v___x_1576_; size_t v___x_1577_; uint8_t v___x_1578_; 
v_fn_1572_ = lean_ctor_get(v_e_1571_, 0);
v_arg_1573_ = lean_ctor_get(v_e_1571_, 1);
lean_inc_ref(v_fn_1572_);
v___x_1574_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(v_pu_1568_, v_s_1569_, v_translator_1570_, v_fn_1572_);
lean_inc_ref(v_arg_1573_);
v___x_1575_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1568_, v_s_1569_, v_translator_1570_, v_arg_1573_);
v___x_1576_ = lean_ptr_addr(v_fn_1572_);
v___x_1577_ = lean_ptr_addr(v___x_1574_);
v___x_1578_ = lean_usize_dec_eq(v___x_1576_, v___x_1577_);
if (v___x_1578_ == 0)
{
lean_object* v___x_1579_; 
lean_dec_ref_known(v_e_1571_, 2);
v___x_1579_ = l_Lean_Expr_app___override(v___x_1574_, v___x_1575_);
return v___x_1579_;
}
else
{
size_t v___x_1580_; size_t v___x_1581_; uint8_t v___x_1582_; 
v___x_1580_ = lean_ptr_addr(v_arg_1573_);
v___x_1581_ = lean_ptr_addr(v___x_1575_);
v___x_1582_ = lean_usize_dec_eq(v___x_1580_, v___x_1581_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; 
lean_dec_ref_known(v_e_1571_, 2);
v___x_1583_ = l_Lean_Expr_app___override(v___x_1574_, v___x_1575_);
return v___x_1583_;
}
else
{
lean_dec_ref(v___x_1575_);
lean_dec_ref(v___x_1574_);
return v_e_1571_;
}
}
}
else
{
lean_object* v___x_1584_; 
v___x_1584_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1568_, v_s_1569_, v_translator_1570_, v_e_1571_);
return v___x_1584_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp___boxed(lean_object* v_pu_1585_, lean_object* v_s_1586_, lean_object* v_translator_1587_, lean_object* v_e_1588_){
_start:
{
uint8_t v_pu_boxed_1589_; uint8_t v_translator_boxed_1590_; lean_object* v_res_1591_; 
v_pu_boxed_1589_ = lean_unbox(v_pu_1585_);
v_translator_boxed_1590_ = lean_unbox(v_translator_1587_);
v_res_1591_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(v_pu_boxed_1589_, v_s_1586_, v_translator_boxed_1590_, v_e_1588_);
lean_dec_ref(v_s_1586_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___boxed(lean_object* v_pu_1592_, lean_object* v_s_1593_, lean_object* v_translator_1594_, lean_object* v_e_1595_){
_start:
{
uint8_t v_pu_boxed_1596_; uint8_t v_translator_boxed_1597_; lean_object* v_res_1598_; 
v_pu_boxed_1596_ = lean_unbox(v_pu_1592_);
v_translator_boxed_1597_ = lean_unbox(v_translator_1594_);
v_res_1598_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_boxed_1596_, v_s_1593_, v_translator_boxed_1597_, v_e_1595_);
lean_dec_ref(v_s_1593_);
return v_res_1598_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp(uint8_t v_pu_1599_, lean_object* v_s_1600_, lean_object* v_e_1601_, uint8_t v_translator_1602_){
_start:
{
lean_object* v___x_1603_; 
v___x_1603_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1599_, v_s_1600_, v_translator_1602_, v_e_1601_);
return v___x_1603_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp___boxed(lean_object* v_pu_1604_, lean_object* v_s_1605_, lean_object* v_e_1606_, lean_object* v_translator_1607_){
_start:
{
uint8_t v_pu_boxed_1608_; uint8_t v_translator_boxed_1609_; lean_object* v_res_1610_; 
v_pu_boxed_1608_ = lean_unbox(v_pu_1604_);
v_translator_boxed_1609_ = lean_unbox(v_translator_1607_);
v_res_1610_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp(v_pu_boxed_1608_, v_s_1605_, v_e_1606_, v_translator_boxed_1609_);
lean_dec_ref(v_s_1605_);
return v_res_1610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl(lean_object* v_x_1611_){
_start:
{
lean_object* v___x_1612_; 
v___x_1612_ = lean_obj_tag_nat(v_x_1611_);
return v___x_1612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl___boxed(lean_object* v_x_1613_){
_start:
{
lean_object* v_res_1614_; 
v_res_1614_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl(v_x_1613_);
lean_dec(v_x_1613_);
return v_res_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(lean_object* v_t_1615_, lean_object* v_k_1616_){
_start:
{
if (lean_obj_tag(v_t_1615_) == 0)
{
lean_object* v_fvarId_1617_; lean_object* v___x_1618_; 
v_fvarId_1617_ = lean_ctor_get(v_t_1615_, 0);
lean_inc(v_fvarId_1617_);
lean_dec_ref_known(v_t_1615_, 1);
v___x_1618_ = lean_apply_1(v_k_1616_, v_fvarId_1617_);
return v___x_1618_;
}
else
{
return v_k_1616_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim(lean_object* v_motive_1619_, lean_object* v_ctorIdx_1620_, lean_object* v_t_1621_, lean_object* v_h_1622_, lean_object* v_k_1623_){
_start:
{
lean_object* v___x_1624_; 
v___x_1624_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1621_, v_k_1623_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___boxed(lean_object* v_motive_1625_, lean_object* v_ctorIdx_1626_, lean_object* v_t_1627_, lean_object* v_h_1628_, lean_object* v_k_1629_){
_start:
{
lean_object* v_res_1630_; 
v_res_1630_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim(v_motive_1625_, v_ctorIdx_1626_, v_t_1627_, v_h_1628_, v_k_1629_);
lean_dec(v_ctorIdx_1626_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_fvar_elim___redArg(lean_object* v_t_1631_, lean_object* v_fvar_1632_){
_start:
{
lean_object* v___x_1633_; 
v___x_1633_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1631_, v_fvar_1632_);
return v___x_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_fvar_elim(lean_object* v_motive_1634_, lean_object* v_t_1635_, lean_object* v_h_1636_, lean_object* v_fvar_1637_){
_start:
{
lean_object* v___x_1638_; 
v___x_1638_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1635_, v_fvar_1637_);
return v___x_1638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_erased_elim___redArg(lean_object* v_t_1639_, lean_object* v_erased_1640_){
_start:
{
lean_object* v___x_1641_; 
v___x_1641_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1639_, v_erased_1640_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_erased_elim(lean_object* v_motive_1642_, lean_object* v_t_1643_, lean_object* v_h_1644_, lean_object* v_erased_1645_){
_start:
{
lean_object* v___x_1646_; 
v___x_1646_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1643_, v_erased_1645_);
return v___x_1646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg(lean_object* v_s_1651_, lean_object* v_fvarId_1652_, uint8_t v_translator_1653_){
_start:
{
lean_object* v___x_1654_; 
v___x_1654_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_s_1651_, v_fvarId_1652_);
if (lean_obj_tag(v___x_1654_) == 0)
{
lean_object* v___x_1655_; 
v___x_1655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1655_, 0, v_fvarId_1652_);
return v___x_1655_;
}
else
{
lean_object* v_val_1656_; 
lean_dec(v_fvarId_1652_);
v_val_1656_ = lean_ctor_get(v___x_1654_, 0);
lean_inc(v_val_1656_);
lean_dec_ref_known(v___x_1654_, 1);
if (lean_obj_tag(v_val_1656_) == 1)
{
if (v_translator_1653_ == 0)
{
lean_object* v_fvarId_1657_; 
v_fvarId_1657_ = lean_ctor_get(v_val_1656_, 0);
lean_inc(v_fvarId_1657_);
lean_dec_ref_known(v_val_1656_, 1);
v_fvarId_1652_ = v_fvarId_1657_;
goto _start;
}
else
{
lean_object* v_fvarId_1659_; lean_object* v___x_1661_; uint8_t v_isShared_1662_; uint8_t v_isSharedCheck_1666_; 
v_fvarId_1659_ = lean_ctor_get(v_val_1656_, 0);
v_isSharedCheck_1666_ = !lean_is_exclusive(v_val_1656_);
if (v_isSharedCheck_1666_ == 0)
{
v___x_1661_ = v_val_1656_;
v_isShared_1662_ = v_isSharedCheck_1666_;
goto v_resetjp_1660_;
}
else
{
lean_inc(v_fvarId_1659_);
lean_dec(v_val_1656_);
v___x_1661_ = lean_box(0);
v_isShared_1662_ = v_isSharedCheck_1666_;
goto v_resetjp_1660_;
}
v_resetjp_1660_:
{
lean_object* v___x_1664_; 
if (v_isShared_1662_ == 0)
{
lean_ctor_set_tag(v___x_1661_, 0);
v___x_1664_ = v___x_1661_;
goto v_reusejp_1663_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v_fvarId_1659_);
v___x_1664_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1663_;
}
v_reusejp_1663_:
{
return v___x_1664_;
}
}
}
}
else
{
lean_object* v___x_1667_; 
lean_dec(v_val_1656_);
v___x_1667_ = lean_box(1);
return v___x_1667_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg___boxed(lean_object* v_s_1668_, lean_object* v_fvarId_1669_, lean_object* v_translator_1670_){
_start:
{
uint8_t v_translator_boxed_1671_; lean_object* v_res_1672_; 
v_translator_boxed_1671_ = lean_unbox(v_translator_1670_);
v_res_1672_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1668_, v_fvarId_1669_, v_translator_boxed_1671_);
lean_dec_ref(v_s_1668_);
return v_res_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp(uint8_t v_pu_1673_, lean_object* v_s_1674_, lean_object* v_fvarId_1675_, uint8_t v_translator_1676_){
_start:
{
lean_object* v___x_1677_; 
v___x_1677_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1674_, v_fvarId_1675_, v_translator_1676_);
return v___x_1677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___boxed(lean_object* v_pu_1678_, lean_object* v_s_1679_, lean_object* v_fvarId_1680_, lean_object* v_translator_1681_){
_start:
{
uint8_t v_pu_boxed_1682_; uint8_t v_translator_boxed_1683_; lean_object* v_res_1684_; 
v_pu_boxed_1682_ = lean_unbox(v_pu_1678_);
v_translator_boxed_1683_ = lean_unbox(v_translator_1681_);
v_res_1684_ = l_Lean_Compiler_LCNF_normFVarImp(v_pu_boxed_1682_, v_s_1679_, v_fvarId_1680_, v_translator_boxed_1683_);
lean_dec_ref(v_s_1679_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(uint8_t v_pu_1685_, lean_object* v_s_1686_, lean_object* v_arg_1687_, uint8_t v_translator_1688_){
_start:
{
switch(lean_obj_tag(v_arg_1687_))
{
case 0:
{
return v_arg_1687_;
}
case 1:
{
lean_object* v_fvarId_1689_; lean_object* v___x_1690_; 
v_fvarId_1689_ = lean_ctor_get(v_arg_1687_, 0);
v___x_1690_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_s_1686_, v_fvarId_1689_);
if (lean_obj_tag(v___x_1690_) == 0)
{
return v_arg_1687_;
}
else
{
lean_object* v_val_1691_; 
lean_dec_ref_known(v_arg_1687_, 1);
v_val_1691_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_val_1691_);
lean_dec_ref_known(v___x_1690_, 1);
switch(lean_obj_tag(v_val_1691_))
{
case 0:
{
lean_object* v___x_1692_; 
v___x_1692_ = lean_box(0);
return v___x_1692_;
}
case 1:
{
lean_object* v_fvarId_1693_; lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1701_; 
v_fvarId_1693_ = lean_ctor_get(v_val_1691_, 0);
v_isSharedCheck_1701_ = !lean_is_exclusive(v_val_1691_);
if (v_isSharedCheck_1701_ == 0)
{
v___x_1695_ = v_val_1691_;
v_isShared_1696_ = v_isSharedCheck_1701_;
goto v_resetjp_1694_;
}
else
{
lean_inc(v_fvarId_1693_);
lean_dec(v_val_1691_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1701_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1698_; 
if (v_isShared_1696_ == 0)
{
v___x_1698_ = v___x_1695_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v_fvarId_1693_);
v___x_1698_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
if (v_translator_1688_ == 0)
{
v_arg_1687_ = v___x_1698_;
goto _start;
}
else
{
return v___x_1698_;
}
}
}
}
default: 
{
lean_object* v_expr_1702_; lean_object* v___x_1704_; uint8_t v_isShared_1705_; uint8_t v_isSharedCheck_1709_; 
v_expr_1702_ = lean_ctor_get(v_val_1691_, 0);
v_isSharedCheck_1709_ = !lean_is_exclusive(v_val_1691_);
if (v_isSharedCheck_1709_ == 0)
{
v___x_1704_ = v_val_1691_;
v_isShared_1705_ = v_isSharedCheck_1709_;
goto v_resetjp_1703_;
}
else
{
lean_inc(v_expr_1702_);
lean_dec(v_val_1691_);
v___x_1704_ = lean_box(0);
v_isShared_1705_ = v_isSharedCheck_1709_;
goto v_resetjp_1703_;
}
v_resetjp_1703_:
{
lean_object* v___x_1707_; 
if (v_isShared_1705_ == 0)
{
v___x_1707_ = v___x_1704_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v_expr_1702_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
return v___x_1707_;
}
}
}
}
}
}
default: 
{
lean_object* v_expr_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v_expr_1710_ = lean_ctor_get(v_arg_1687_, 0);
lean_inc_ref(v_expr_1710_);
v___x_1711_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1685_, v_s_1686_, v_translator_1688_, v_expr_1710_);
v___x_1712_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateTypeImp(v_pu_1685_, v_arg_1687_, v___x_1711_);
return v___x_1712_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp___boxed(lean_object* v_pu_1713_, lean_object* v_s_1714_, lean_object* v_arg_1715_, lean_object* v_translator_1716_){
_start:
{
uint8_t v_pu_boxed_1717_; uint8_t v_translator_boxed_1718_; lean_object* v_res_1719_; 
v_pu_boxed_1717_ = lean_unbox(v_pu_1713_);
v_translator_boxed_1718_ = lean_unbox(v_translator_1716_);
v_res_1719_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_boxed_1717_, v_s_1714_, v_arg_1715_, v_translator_boxed_1718_);
lean_dec_ref(v_s_1714_);
return v_res_1719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(uint8_t v_pu_1720_, lean_object* v_s_1721_, uint8_t v_translator_1722_, lean_object* v_i_1723_, lean_object* v_as_1724_){
_start:
{
lean_object* v___x_1725_; uint8_t v___x_1726_; 
v___x_1725_ = lean_array_get_size(v_as_1724_);
v___x_1726_ = lean_nat_dec_lt(v_i_1723_, v___x_1725_);
if (v___x_1726_ == 0)
{
lean_dec(v_i_1723_);
return v_as_1724_;
}
else
{
lean_object* v_a_1727_; lean_object* v___x_1728_; size_t v___x_1729_; size_t v___x_1730_; uint8_t v___x_1731_; 
v_a_1727_ = lean_array_fget_borrowed(v_as_1724_, v_i_1723_);
lean_inc(v_a_1727_);
v___x_1728_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_1720_, v_s_1721_, v_a_1727_, v_translator_1722_);
v___x_1729_ = lean_ptr_addr(v_a_1727_);
v___x_1730_ = lean_ptr_addr(v___x_1728_);
v___x_1731_ = lean_usize_dec_eq(v___x_1729_, v___x_1730_);
if (v___x_1731_ == 0)
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1732_ = lean_unsigned_to_nat(1u);
v___x_1733_ = lean_nat_add(v_i_1723_, v___x_1732_);
v___x_1734_ = lean_array_fset(v_as_1724_, v_i_1723_, v___x_1728_);
lean_dec(v_i_1723_);
v_i_1723_ = v___x_1733_;
v_as_1724_ = v___x_1734_;
goto _start;
}
else
{
lean_object* v___x_1736_; lean_object* v___x_1737_; 
lean_dec(v___x_1728_);
v___x_1736_ = lean_unsigned_to_nat(1u);
v___x_1737_ = lean_nat_add(v_i_1723_, v___x_1736_);
lean_dec(v_i_1723_);
v_i_1723_ = v___x_1737_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0___boxed(lean_object* v_pu_1739_, lean_object* v_s_1740_, lean_object* v_translator_1741_, lean_object* v_i_1742_, lean_object* v_as_1743_){
_start:
{
uint8_t v_pu_boxed_1744_; uint8_t v_translator_boxed_1745_; lean_object* v_res_1746_; 
v_pu_boxed_1744_ = lean_unbox(v_pu_1739_);
v_translator_boxed_1745_ = lean_unbox(v_translator_1741_);
v_res_1746_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(v_pu_boxed_1744_, v_s_1740_, v_translator_boxed_1745_, v_i_1742_, v_as_1743_);
lean_dec_ref(v_s_1740_);
return v_res_1746_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(uint8_t v_pu_1747_, lean_object* v_s_1748_, lean_object* v_args_1749_, uint8_t v_translator_1750_){
_start:
{
lean_object* v___x_1751_; lean_object* v___x_1752_; 
v___x_1751_ = lean_unsigned_to_nat(0u);
v___x_1752_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(v_pu_1747_, v_s_1748_, v_translator_1750_, v___x_1751_, v_args_1749_);
return v___x_1752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp___boxed(lean_object* v_pu_1753_, lean_object* v_s_1754_, lean_object* v_args_1755_, lean_object* v_translator_1756_){
_start:
{
uint8_t v_pu_boxed_1757_; uint8_t v_translator_boxed_1758_; lean_object* v_res_1759_; 
v_pu_boxed_1757_ = lean_unbox(v_pu_1753_);
v_translator_boxed_1758_ = lean_unbox(v_translator_1756_);
v_res_1759_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_boxed_1757_, v_s_1754_, v_args_1755_, v_translator_boxed_1758_);
lean_dec_ref(v_s_1754_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(uint8_t v_pu_1760_, lean_object* v_s_1761_, lean_object* v_e_1762_, uint8_t v_translator_1763_){
_start:
{
lean_object* v_fvarId_1765_; lean_object* v_args_1771_; 
switch(lean_obj_tag(v_e_1762_))
{
case 2:
{
lean_object* v_struct_1774_; lean_object* v___x_1775_; 
v_struct_1774_ = lean_ctor_get(v_e_1762_, 2);
lean_inc(v_struct_1774_);
v___x_1775_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1761_, v_struct_1774_, v_translator_1763_);
if (lean_obj_tag(v___x_1775_) == 0)
{
lean_object* v_fvarId_1776_; lean_object* v___x_1777_; 
v_fvarId_1776_ = lean_ctor_get(v___x_1775_, 0);
lean_inc(v_fvarId_1776_);
lean_dec_ref_known(v___x_1775_, 1);
v___x_1777_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1760_, v_e_1762_, v_fvarId_1776_);
return v___x_1777_;
}
else
{
lean_object* v___x_1778_; 
lean_dec_ref_known(v_e_1762_, 3);
v___x_1778_ = lean_box(1);
return v___x_1778_;
}
}
case 3:
{
lean_object* v_args_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; 
v_args_1779_ = lean_ctor_get(v_e_1762_, 2);
lean_inc_ref(v_args_1779_);
v___x_1780_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1760_, v_s_1761_, v_args_1779_, v_translator_1763_);
v___x_1781_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1762_, v___x_1780_);
return v___x_1781_;
}
case 4:
{
lean_object* v_fvarId_1782_; lean_object* v_args_1783_; lean_object* v___x_1784_; 
v_fvarId_1782_ = lean_ctor_get(v_e_1762_, 0);
v_args_1783_ = lean_ctor_get(v_e_1762_, 1);
lean_inc(v_fvarId_1782_);
v___x_1784_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1761_, v_fvarId_1782_, v_translator_1763_);
if (lean_obj_tag(v___x_1784_) == 0)
{
lean_object* v_fvarId_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v_fvarId_1785_ = lean_ctor_get(v___x_1784_, 0);
lean_inc(v_fvarId_1785_);
lean_dec_ref_known(v___x_1784_, 1);
lean_inc_ref(v_args_1783_);
v___x_1786_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1760_, v_s_1761_, v_args_1783_, v_translator_1763_);
v___x_1787_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateFVarImp___redArg(v_e_1762_, v_fvarId_1785_, v___x_1786_);
return v___x_1787_;
}
else
{
lean_object* v___x_1788_; 
lean_dec_ref_known(v_e_1762_, 2);
v___x_1788_ = lean_box(1);
return v___x_1788_;
}
}
case 5:
{
lean_object* v_args_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v_args_1789_ = lean_ctor_get(v_e_1762_, 1);
lean_inc_ref(v_args_1789_);
v___x_1790_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1760_, v_s_1761_, v_args_1789_, v_translator_1763_);
v___x_1791_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1762_, v___x_1790_);
return v___x_1791_;
}
case 6:
{
lean_object* v_var_1792_; 
v_var_1792_ = lean_ctor_get(v_e_1762_, 1);
lean_inc(v_var_1792_);
v_fvarId_1765_ = v_var_1792_;
goto v___jp_1764_;
}
case 7:
{
lean_object* v_var_1793_; 
v_var_1793_ = lean_ctor_get(v_e_1762_, 1);
lean_inc(v_var_1793_);
v_fvarId_1765_ = v_var_1793_;
goto v___jp_1764_;
}
case 8:
{
lean_object* v_var_1794_; lean_object* v___x_1795_; 
v_var_1794_ = lean_ctor_get(v_e_1762_, 2);
lean_inc(v_var_1794_);
v___x_1795_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1761_, v_var_1794_, v_translator_1763_);
if (lean_obj_tag(v___x_1795_) == 0)
{
lean_object* v_fvarId_1796_; lean_object* v___x_1797_; 
v_fvarId_1796_ = lean_ctor_get(v___x_1795_, 0);
lean_inc(v_fvarId_1796_);
lean_dec_ref_known(v___x_1795_, 1);
v___x_1797_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1760_, v_e_1762_, v_fvarId_1796_);
return v___x_1797_;
}
else
{
lean_object* v___x_1798_; 
lean_dec_ref_known(v_e_1762_, 3);
v___x_1798_ = lean_box(1);
return v___x_1798_;
}
}
case 9:
{
lean_object* v_args_1799_; 
v_args_1799_ = lean_ctor_get(v_e_1762_, 1);
lean_inc_ref(v_args_1799_);
v_args_1771_ = v_args_1799_;
goto v___jp_1770_;
}
case 10:
{
lean_object* v_args_1800_; 
v_args_1800_ = lean_ctor_get(v_e_1762_, 1);
lean_inc_ref(v_args_1800_);
v_args_1771_ = v_args_1800_;
goto v___jp_1770_;
}
case 11:
{
lean_object* v_n_1801_; lean_object* v_var_1802_; lean_object* v___x_1803_; 
v_n_1801_ = lean_ctor_get(v_e_1762_, 0);
lean_inc(v_n_1801_);
v_var_1802_ = lean_ctor_get(v_e_1762_, 1);
lean_inc(v_var_1802_);
v___x_1803_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1761_, v_var_1802_, v_translator_1763_);
if (lean_obj_tag(v___x_1803_) == 0)
{
lean_object* v_fvarId_1804_; lean_object* v___x_1805_; 
v_fvarId_1804_ = lean_ctor_get(v___x_1803_, 0);
lean_inc(v_fvarId_1804_);
lean_dec_ref_known(v___x_1803_, 1);
v___x_1805_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateResetImp___redArg(v_e_1762_, v_n_1801_, v_fvarId_1804_);
return v___x_1805_;
}
else
{
lean_object* v___x_1806_; 
lean_dec_ref_known(v_e_1762_, 2);
lean_dec(v_n_1801_);
v___x_1806_ = lean_box(1);
return v___x_1806_;
}
}
case 12:
{
lean_object* v_var_1807_; lean_object* v_i_1808_; uint8_t v_updateHeader_1809_; lean_object* v_args_1810_; lean_object* v___x_1811_; 
v_var_1807_ = lean_ctor_get(v_e_1762_, 0);
v_i_1808_ = lean_ctor_get(v_e_1762_, 1);
lean_inc_ref(v_i_1808_);
v_updateHeader_1809_ = lean_ctor_get_uint8(v_e_1762_, sizeof(void*)*3);
v_args_1810_ = lean_ctor_get(v_e_1762_, 2);
lean_inc(v_var_1807_);
v___x_1811_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1761_, v_var_1807_, v_translator_1763_);
if (lean_obj_tag(v___x_1811_) == 0)
{
lean_object* v_fvarId_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; 
v_fvarId_1812_ = lean_ctor_get(v___x_1811_, 0);
lean_inc(v_fvarId_1812_);
lean_dec_ref_known(v___x_1811_, 1);
lean_inc_ref(v_args_1810_);
v___x_1813_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1760_, v_s_1761_, v_args_1810_, v_translator_1763_);
v___x_1814_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateReuseImp___redArg(v_e_1762_, v_fvarId_1812_, v_i_1808_, v_updateHeader_1809_, v___x_1813_);
return v___x_1814_;
}
else
{
lean_object* v___x_1815_; 
lean_dec_ref(v_i_1808_);
lean_dec_ref_known(v_e_1762_, 3);
v___x_1815_ = lean_box(1);
return v___x_1815_;
}
}
case 13:
{
lean_object* v_ty_1816_; lean_object* v_fvarId_1817_; lean_object* v___x_1818_; 
v_ty_1816_ = lean_ctor_get(v_e_1762_, 0);
lean_inc_ref(v_ty_1816_);
v_fvarId_1817_ = lean_ctor_get(v_e_1762_, 1);
lean_inc(v_fvarId_1817_);
v___x_1818_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1761_, v_fvarId_1817_, v_translator_1763_);
if (lean_obj_tag(v___x_1818_) == 0)
{
lean_object* v_fvarId_1819_; lean_object* v___x_1820_; 
v_fvarId_1819_ = lean_ctor_get(v___x_1818_, 0);
lean_inc(v_fvarId_1819_);
lean_dec_ref_known(v___x_1818_, 1);
v___x_1820_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateBoxImp___redArg(v_e_1762_, v_ty_1816_, v_fvarId_1819_);
return v___x_1820_;
}
else
{
lean_object* v___x_1821_; 
lean_dec_ref_known(v_e_1762_, 2);
lean_dec_ref(v_ty_1816_);
v___x_1821_ = lean_box(1);
return v___x_1821_;
}
}
case 14:
{
lean_object* v_fvarId_1822_; lean_object* v___x_1823_; 
v_fvarId_1822_ = lean_ctor_get(v_e_1762_, 0);
lean_inc(v_fvarId_1822_);
v___x_1823_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1761_, v_fvarId_1822_, v_translator_1763_);
if (lean_obj_tag(v___x_1823_) == 0)
{
lean_object* v_fvarId_1824_; lean_object* v___x_1825_; 
v_fvarId_1824_ = lean_ctor_get(v___x_1823_, 0);
lean_inc(v_fvarId_1824_);
lean_dec_ref_known(v___x_1823_, 1);
v___x_1825_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateUnboxImp___redArg(v_e_1762_, v_fvarId_1824_);
return v___x_1825_;
}
else
{
lean_object* v___x_1826_; 
lean_dec_ref_known(v_e_1762_, 1);
v___x_1826_ = lean_box(1);
return v___x_1826_;
}
}
case 15:
{
lean_object* v_fvarId_1827_; lean_object* v___x_1828_; 
v_fvarId_1827_ = lean_ctor_get(v_e_1762_, 0);
lean_inc(v_fvarId_1827_);
v___x_1828_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1761_, v_fvarId_1827_, v_translator_1763_);
if (lean_obj_tag(v___x_1828_) == 0)
{
lean_object* v_fvarId_1829_; lean_object* v___x_1830_; 
v_fvarId_1829_ = lean_ctor_get(v___x_1828_, 0);
lean_inc(v_fvarId_1829_);
lean_dec_ref_known(v___x_1828_, 1);
v___x_1830_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateIsSharedImp___redArg(v_e_1762_, v_fvarId_1829_);
return v___x_1830_;
}
else
{
lean_object* v___x_1831_; 
lean_dec_ref_known(v_e_1762_, 1);
v___x_1831_ = lean_box(1);
return v___x_1831_;
}
}
default: 
{
return v_e_1762_;
}
}
v___jp_1764_:
{
lean_object* v___x_1766_; 
v___x_1766_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1761_, v_fvarId_1765_, v_translator_1763_);
if (lean_obj_tag(v___x_1766_) == 0)
{
lean_object* v_fvarId_1767_; lean_object* v___x_1768_; 
v_fvarId_1767_ = lean_ctor_get(v___x_1766_, 0);
lean_inc(v_fvarId_1767_);
lean_dec_ref_known(v___x_1766_, 1);
v___x_1768_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1760_, v_e_1762_, v_fvarId_1767_);
return v___x_1768_;
}
else
{
lean_object* v___x_1769_; 
lean_dec(v_e_1762_);
v___x_1769_ = lean_box(1);
return v___x_1769_;
}
}
v___jp_1770_:
{
lean_object* v___x_1772_; lean_object* v___x_1773_; 
v___x_1772_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1760_, v_s_1761_, v_args_1771_, v_translator_1763_);
v___x_1773_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1762_, v___x_1772_);
return v___x_1773_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp___boxed(lean_object* v_pu_1832_, lean_object* v_s_1833_, lean_object* v_e_1834_, lean_object* v_translator_1835_){
_start:
{
uint8_t v_pu_boxed_1836_; uint8_t v_translator_boxed_1837_; lean_object* v_res_1838_; 
v_pu_boxed_1836_ = lean_unbox(v_pu_1832_);
v_translator_boxed_1837_ = lean_unbox(v_translator_1835_);
v_res_1838_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_boxed_1836_, v_s_1833_, v_e_1834_, v_translator_boxed_1837_);
lean_dec_ref(v_s_1833_);
return v_res_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift___redArg(lean_object* v_inst_1839_, lean_object* v_inst_1840_){
_start:
{
lean_object* v___x_1841_; 
v___x_1841_ = lean_apply_2(v_inst_1839_, lean_box(0), v_inst_1840_);
return v___x_1841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift(uint8_t v_pu_1842_, uint8_t v_t_1843_, lean_object* v_m_1844_, lean_object* v_n_1845_, lean_object* v_inst_1846_, lean_object* v_inst_1847_){
_start:
{
lean_object* v___x_1848_; 
v___x_1848_ = lean_apply_2(v_inst_1846_, lean_box(0), v_inst_1847_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift___boxed(lean_object* v_pu_1849_, lean_object* v_t_1850_, lean_object* v_m_1851_, lean_object* v_n_1852_, lean_object* v_inst_1853_, lean_object* v_inst_1854_){
_start:
{
uint8_t v_pu_boxed_1855_; uint8_t v_t_boxed_1856_; lean_object* v_res_1857_; 
v_pu_boxed_1855_ = lean_unbox(v_pu_1849_);
v_t_boxed_1856_ = lean_unbox(v_t_1850_);
v_res_1857_ = l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift(v_pu_boxed_1855_, v_t_boxed_1856_, v_m_1851_, v_n_1852_, v_inst_1853_, v_inst_1854_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0(lean_object* v_inst_1858_, lean_object* v_inst_1859_, lean_object* v_f_1860_){
_start:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1861_ = lean_apply_1(v_inst_1858_, v_f_1860_);
v___x_1862_ = lean_apply_2(v_inst_1859_, lean_box(0), v___x_1861_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg(lean_object* v_inst_1863_, lean_object* v_inst_1864_){
_start:
{
lean_object* v___f_1865_; 
v___f_1865_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1865_, 0, v_inst_1864_);
lean_closure_set(v___f_1865_, 1, v_inst_1863_);
return v___f_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift(uint8_t v_pu_1866_, lean_object* v_m_1867_, lean_object* v_n_1868_, lean_object* v_inst_1869_, lean_object* v_inst_1870_){
_start:
{
lean_object* v___f_1871_; 
v___f_1871_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1871_, 0, v_inst_1870_);
lean_closure_set(v___f_1871_, 1, v_inst_1869_);
return v___f_1871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___boxed(lean_object* v_pu_1872_, lean_object* v_m_1873_, lean_object* v_n_1874_, lean_object* v_inst_1875_, lean_object* v_inst_1876_){
_start:
{
uint8_t v_pu_boxed_1877_; lean_object* v_res_1878_; 
v_pu_boxed_1877_ = lean_unbox(v_pu_1872_);
v_res_1878_ = l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift(v_pu_boxed_1877_, v_m_1873_, v_n_1874_, v_inst_1875_, v_inst_1876_);
return v_res_1878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___redArg___lam__0(lean_object* v___x_1879_, lean_object* v___x_1880_, lean_object* v_fvarId_1881_, lean_object* v_arg_1882_, lean_object* v_s_1883_){
_start:
{
lean_object* v___x_1884_; 
v___x_1884_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_1879_, v___x_1880_, v_s_1883_, v_fvarId_1881_, v_arg_1882_);
return v___x_1884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___redArg(lean_object* v_inst_1887_, lean_object* v_fvarId_1888_, lean_object* v_arg_1889_){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___f_1892_; lean_object* v___x_1893_; 
v___x_1890_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1891_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1892_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1892_, 0, v___x_1890_);
lean_closure_set(v___f_1892_, 1, v___x_1891_);
lean_closure_set(v___f_1892_, 2, v_fvarId_1888_);
lean_closure_set(v___f_1892_, 3, v_arg_1889_);
v___x_1893_ = lean_apply_1(v_inst_1887_, v___f_1892_);
return v___x_1893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst(lean_object* v_m_1894_, uint8_t v_pu_1895_, lean_object* v_inst_1896_, lean_object* v_fvarId_1897_, lean_object* v_arg_1898_){
_start:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___f_1901_; lean_object* v___x_1902_; 
v___x_1899_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1900_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1901_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1901_, 0, v___x_1899_);
lean_closure_set(v___f_1901_, 1, v___x_1900_);
lean_closure_set(v___f_1901_, 2, v_fvarId_1897_);
lean_closure_set(v___f_1901_, 3, v_arg_1898_);
v___x_1902_ = lean_apply_1(v_inst_1896_, v___f_1901_);
return v___x_1902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___boxed(lean_object* v_m_1903_, lean_object* v_pu_1904_, lean_object* v_inst_1905_, lean_object* v_fvarId_1906_, lean_object* v_arg_1907_){
_start:
{
uint8_t v_pu_boxed_1908_; lean_object* v_res_1909_; 
v_pu_boxed_1908_ = lean_unbox(v_pu_1904_);
v_res_1909_ = l_Lean_Compiler_LCNF_addSubst(v_m_1903_, v_pu_boxed_1908_, v_inst_1905_, v_fvarId_1906_, v_arg_1907_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0(lean_object* v_fvarId_x27_1910_, lean_object* v___x_1911_, lean_object* v___x_1912_, lean_object* v_fvarId_1913_, lean_object* v_s_1914_){
_start:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1915_, 0, v_fvarId_x27_1910_);
v___x_1916_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_1911_, v___x_1912_, v_s_1914_, v_fvarId_1913_, v___x_1915_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___redArg(lean_object* v_inst_1917_, lean_object* v_fvarId_1918_, lean_object* v_fvarId_x27_1919_){
_start:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___f_1922_; lean_object* v___x_1923_; 
v___x_1920_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1921_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1922_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1922_, 0, v_fvarId_x27_1919_);
lean_closure_set(v___f_1922_, 1, v___x_1920_);
lean_closure_set(v___f_1922_, 2, v___x_1921_);
lean_closure_set(v___f_1922_, 3, v_fvarId_1918_);
v___x_1923_ = lean_apply_1(v_inst_1917_, v___f_1922_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst(lean_object* v_m_1924_, uint8_t v_ph_1925_, lean_object* v_inst_1926_, lean_object* v_fvarId_1927_, lean_object* v_fvarId_x27_1928_){
_start:
{
lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___f_1931_; lean_object* v___x_1932_; 
v___x_1929_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1930_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1931_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1931_, 0, v_fvarId_x27_1928_);
lean_closure_set(v___f_1931_, 1, v___x_1929_);
lean_closure_set(v___f_1931_, 2, v___x_1930_);
lean_closure_set(v___f_1931_, 3, v_fvarId_1927_);
v___x_1932_ = lean_apply_1(v_inst_1926_, v___f_1931_);
return v___x_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___boxed(lean_object* v_m_1933_, lean_object* v_ph_1934_, lean_object* v_inst_1935_, lean_object* v_fvarId_1936_, lean_object* v_fvarId_x27_1937_){
_start:
{
uint8_t v_ph_boxed_1938_; lean_object* v_res_1939_; 
v_ph_boxed_1938_ = lean_unbox(v_ph_1934_);
v_res_1939_ = l_Lean_Compiler_LCNF_addFVarSubst(v_m_1933_, v_ph_boxed_1938_, v_inst_1935_, v_fvarId_1936_, v_fvarId_x27_1937_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___lam__0(lean_object* v_fvarId_1940_, uint8_t v_t_1941_, lean_object* v_toPure_1942_, lean_object* v_____do__lift_1943_){
_start:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; 
v___x_1944_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_____do__lift_1943_, v_fvarId_1940_, v_t_1941_);
v___x_1945_ = lean_apply_2(v_toPure_1942_, lean_box(0), v___x_1944_);
return v___x_1945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed(lean_object* v_fvarId_1946_, lean_object* v_t_1947_, lean_object* v_toPure_1948_, lean_object* v_____do__lift_1949_){
_start:
{
uint8_t v_t_boxed_1950_; lean_object* v_res_1951_; 
v_t_boxed_1950_ = lean_unbox(v_t_1947_);
v_res_1951_ = l_Lean_Compiler_LCNF_normFVar___redArg___lam__0(v_fvarId_1946_, v_t_boxed_1950_, v_toPure_1948_, v_____do__lift_1949_);
lean_dec_ref(v_____do__lift_1949_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg(uint8_t v_t_1952_, lean_object* v_inst_1953_, lean_object* v_inst_1954_, lean_object* v_fvarId_1955_){
_start:
{
lean_object* v_toApplicative_1956_; lean_object* v_toBind_1957_; lean_object* v_toPure_1958_; lean_object* v___x_1959_; lean_object* v___f_1960_; lean_object* v___x_1961_; 
v_toApplicative_1956_ = lean_ctor_get(v_inst_1954_, 0);
lean_inc_ref(v_toApplicative_1956_);
v_toBind_1957_ = lean_ctor_get(v_inst_1954_, 1);
lean_inc(v_toBind_1957_);
lean_dec_ref(v_inst_1954_);
v_toPure_1958_ = lean_ctor_get(v_toApplicative_1956_, 1);
lean_inc(v_toPure_1958_);
lean_dec_ref(v_toApplicative_1956_);
v___x_1959_ = lean_box(v_t_1952_);
v___f_1960_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1960_, 0, v_fvarId_1955_);
lean_closure_set(v___f_1960_, 1, v___x_1959_);
lean_closure_set(v___f_1960_, 2, v_toPure_1958_);
v___x_1961_ = lean_apply_4(v_toBind_1957_, lean_box(0), lean_box(0), v_inst_1953_, v___f_1960_);
return v___x_1961_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___boxed(lean_object* v_t_1962_, lean_object* v_inst_1963_, lean_object* v_inst_1964_, lean_object* v_fvarId_1965_){
_start:
{
uint8_t v_t_boxed_1966_; lean_object* v_res_1967_; 
v_t_boxed_1966_ = lean_unbox(v_t_1962_);
v_res_1967_ = l_Lean_Compiler_LCNF_normFVar___redArg(v_t_boxed_1966_, v_inst_1963_, v_inst_1964_, v_fvarId_1965_);
return v_res_1967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar(lean_object* v_m_1968_, uint8_t v_pu_1969_, uint8_t v_t_1970_, lean_object* v_inst_1971_, lean_object* v_inst_1972_, lean_object* v_fvarId_1973_){
_start:
{
lean_object* v_toApplicative_1974_; lean_object* v_toBind_1975_; lean_object* v_toPure_1976_; lean_object* v___x_1977_; lean_object* v___f_1978_; lean_object* v___x_1979_; 
v_toApplicative_1974_ = lean_ctor_get(v_inst_1972_, 0);
lean_inc_ref(v_toApplicative_1974_);
v_toBind_1975_ = lean_ctor_get(v_inst_1972_, 1);
lean_inc(v_toBind_1975_);
lean_dec_ref(v_inst_1972_);
v_toPure_1976_ = lean_ctor_get(v_toApplicative_1974_, 1);
lean_inc(v_toPure_1976_);
lean_dec_ref(v_toApplicative_1974_);
v___x_1977_ = lean_box(v_t_1970_);
v___f_1978_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1978_, 0, v_fvarId_1973_);
lean_closure_set(v___f_1978_, 1, v___x_1977_);
lean_closure_set(v___f_1978_, 2, v_toPure_1976_);
v___x_1979_ = lean_apply_4(v_toBind_1975_, lean_box(0), lean_box(0), v_inst_1971_, v___f_1978_);
return v___x_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___boxed(lean_object* v_m_1980_, lean_object* v_pu_1981_, lean_object* v_t_1982_, lean_object* v_inst_1983_, lean_object* v_inst_1984_, lean_object* v_fvarId_1985_){
_start:
{
uint8_t v_pu_boxed_1986_; uint8_t v_t_boxed_1987_; lean_object* v_res_1988_; 
v_pu_boxed_1986_ = lean_unbox(v_pu_1981_);
v_t_boxed_1987_ = lean_unbox(v_t_1982_);
v_res_1988_ = l_Lean_Compiler_LCNF_normFVar(v_m_1980_, v_pu_boxed_1986_, v_t_boxed_1987_, v_inst_1983_, v_inst_1984_, v_fvarId_1985_);
return v_res_1988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___lam__0(uint8_t v_pu_1989_, uint8_t v_t_1990_, lean_object* v_e_1991_, lean_object* v_toPure_1992_, lean_object* v_____do__lift_1993_){
_start:
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1989_, v_____do__lift_1993_, v_t_1990_, v_e_1991_);
v___x_1995_ = lean_apply_2(v_toPure_1992_, lean_box(0), v___x_1994_);
return v___x_1995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed(lean_object* v_pu_1996_, lean_object* v_t_1997_, lean_object* v_e_1998_, lean_object* v_toPure_1999_, lean_object* v_____do__lift_2000_){
_start:
{
uint8_t v_pu_boxed_2001_; uint8_t v_t_boxed_2002_; lean_object* v_res_2003_; 
v_pu_boxed_2001_ = lean_unbox(v_pu_1996_);
v_t_boxed_2002_ = lean_unbox(v_t_1997_);
v_res_2003_ = l_Lean_Compiler_LCNF_normExpr___redArg___lam__0(v_pu_boxed_2001_, v_t_boxed_2002_, v_e_1998_, v_toPure_1999_, v_____do__lift_2000_);
lean_dec_ref(v_____do__lift_2000_);
return v_res_2003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg(uint8_t v_pu_2004_, uint8_t v_t_2005_, lean_object* v_inst_2006_, lean_object* v_inst_2007_, lean_object* v_e_2008_){
_start:
{
lean_object* v_toApplicative_2009_; lean_object* v_toBind_2010_; lean_object* v_toPure_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___f_2014_; lean_object* v___x_2015_; 
v_toApplicative_2009_ = lean_ctor_get(v_inst_2007_, 0);
lean_inc_ref(v_toApplicative_2009_);
v_toBind_2010_ = lean_ctor_get(v_inst_2007_, 1);
lean_inc(v_toBind_2010_);
lean_dec_ref(v_inst_2007_);
v_toPure_2011_ = lean_ctor_get(v_toApplicative_2009_, 1);
lean_inc(v_toPure_2011_);
lean_dec_ref(v_toApplicative_2009_);
v___x_2012_ = lean_box(v_pu_2004_);
v___x_2013_ = lean_box(v_t_2005_);
v___f_2014_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2014_, 0, v___x_2012_);
lean_closure_set(v___f_2014_, 1, v___x_2013_);
lean_closure_set(v___f_2014_, 2, v_e_2008_);
lean_closure_set(v___f_2014_, 3, v_toPure_2011_);
v___x_2015_ = lean_apply_4(v_toBind_2010_, lean_box(0), lean_box(0), v_inst_2006_, v___f_2014_);
return v___x_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___boxed(lean_object* v_pu_2016_, lean_object* v_t_2017_, lean_object* v_inst_2018_, lean_object* v_inst_2019_, lean_object* v_e_2020_){
_start:
{
uint8_t v_pu_boxed_2021_; uint8_t v_t_boxed_2022_; lean_object* v_res_2023_; 
v_pu_boxed_2021_ = lean_unbox(v_pu_2016_);
v_t_boxed_2022_ = lean_unbox(v_t_2017_);
v_res_2023_ = l_Lean_Compiler_LCNF_normExpr___redArg(v_pu_boxed_2021_, v_t_boxed_2022_, v_inst_2018_, v_inst_2019_, v_e_2020_);
return v_res_2023_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr(lean_object* v_m_2024_, uint8_t v_pu_2025_, uint8_t v_t_2026_, lean_object* v_inst_2027_, lean_object* v_inst_2028_, lean_object* v_e_2029_){
_start:
{
lean_object* v_toApplicative_2030_; lean_object* v_toBind_2031_; lean_object* v_toPure_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___f_2035_; lean_object* v___x_2036_; 
v_toApplicative_2030_ = lean_ctor_get(v_inst_2028_, 0);
lean_inc_ref(v_toApplicative_2030_);
v_toBind_2031_ = lean_ctor_get(v_inst_2028_, 1);
lean_inc(v_toBind_2031_);
lean_dec_ref(v_inst_2028_);
v_toPure_2032_ = lean_ctor_get(v_toApplicative_2030_, 1);
lean_inc(v_toPure_2032_);
lean_dec_ref(v_toApplicative_2030_);
v___x_2033_ = lean_box(v_pu_2025_);
v___x_2034_ = lean_box(v_t_2026_);
v___f_2035_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2035_, 0, v___x_2033_);
lean_closure_set(v___f_2035_, 1, v___x_2034_);
lean_closure_set(v___f_2035_, 2, v_e_2029_);
lean_closure_set(v___f_2035_, 3, v_toPure_2032_);
v___x_2036_ = lean_apply_4(v_toBind_2031_, lean_box(0), lean_box(0), v_inst_2027_, v___f_2035_);
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___boxed(lean_object* v_m_2037_, lean_object* v_pu_2038_, lean_object* v_t_2039_, lean_object* v_inst_2040_, lean_object* v_inst_2041_, lean_object* v_e_2042_){
_start:
{
uint8_t v_pu_boxed_2043_; uint8_t v_t_boxed_2044_; lean_object* v_res_2045_; 
v_pu_boxed_2043_ = lean_unbox(v_pu_2038_);
v_t_boxed_2044_ = lean_unbox(v_t_2039_);
v_res_2045_ = l_Lean_Compiler_LCNF_normExpr(v_m_2037_, v_pu_boxed_2043_, v_t_boxed_2044_, v_inst_2040_, v_inst_2041_, v_e_2042_);
return v_res_2045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___lam__0(uint8_t v_pu_2046_, lean_object* v_arg_2047_, uint8_t v_t_2048_, lean_object* v_toPure_2049_, lean_object* v_____do__lift_2050_){
_start:
{
lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2051_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_2046_, v_____do__lift_2050_, v_arg_2047_, v_t_2048_);
v___x_2052_ = lean_apply_2(v_toPure_2049_, lean_box(0), v___x_2051_);
return v___x_2052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed(lean_object* v_pu_2053_, lean_object* v_arg_2054_, lean_object* v_t_2055_, lean_object* v_toPure_2056_, lean_object* v_____do__lift_2057_){
_start:
{
uint8_t v_pu_boxed_2058_; uint8_t v_t_boxed_2059_; lean_object* v_res_2060_; 
v_pu_boxed_2058_ = lean_unbox(v_pu_2053_);
v_t_boxed_2059_ = lean_unbox(v_t_2055_);
v_res_2060_ = l_Lean_Compiler_LCNF_normArg___redArg___lam__0(v_pu_boxed_2058_, v_arg_2054_, v_t_boxed_2059_, v_toPure_2056_, v_____do__lift_2057_);
lean_dec_ref(v_____do__lift_2057_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg(uint8_t v_pu_2061_, uint8_t v_t_2062_, lean_object* v_inst_2063_, lean_object* v_inst_2064_, lean_object* v_arg_2065_){
_start:
{
lean_object* v_toApplicative_2066_; lean_object* v_toBind_2067_; lean_object* v_toPure_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___f_2071_; lean_object* v___x_2072_; 
v_toApplicative_2066_ = lean_ctor_get(v_inst_2064_, 0);
lean_inc_ref(v_toApplicative_2066_);
v_toBind_2067_ = lean_ctor_get(v_inst_2064_, 1);
lean_inc(v_toBind_2067_);
lean_dec_ref(v_inst_2064_);
v_toPure_2068_ = lean_ctor_get(v_toApplicative_2066_, 1);
lean_inc(v_toPure_2068_);
lean_dec_ref(v_toApplicative_2066_);
v___x_2069_ = lean_box(v_pu_2061_);
v___x_2070_ = lean_box(v_t_2062_);
v___f_2071_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2071_, 0, v___x_2069_);
lean_closure_set(v___f_2071_, 1, v_arg_2065_);
lean_closure_set(v___f_2071_, 2, v___x_2070_);
lean_closure_set(v___f_2071_, 3, v_toPure_2068_);
v___x_2072_ = lean_apply_4(v_toBind_2067_, lean_box(0), lean_box(0), v_inst_2063_, v___f_2071_);
return v___x_2072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___boxed(lean_object* v_pu_2073_, lean_object* v_t_2074_, lean_object* v_inst_2075_, lean_object* v_inst_2076_, lean_object* v_arg_2077_){
_start:
{
uint8_t v_pu_boxed_2078_; uint8_t v_t_boxed_2079_; lean_object* v_res_2080_; 
v_pu_boxed_2078_ = lean_unbox(v_pu_2073_);
v_t_boxed_2079_ = lean_unbox(v_t_2074_);
v_res_2080_ = l_Lean_Compiler_LCNF_normArg___redArg(v_pu_boxed_2078_, v_t_boxed_2079_, v_inst_2075_, v_inst_2076_, v_arg_2077_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg(lean_object* v_m_2081_, uint8_t v_pu_2082_, uint8_t v_t_2083_, lean_object* v_inst_2084_, lean_object* v_inst_2085_, lean_object* v_arg_2086_){
_start:
{
lean_object* v_toApplicative_2087_; lean_object* v_toBind_2088_; lean_object* v_toPure_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___f_2092_; lean_object* v___x_2093_; 
v_toApplicative_2087_ = lean_ctor_get(v_inst_2085_, 0);
lean_inc_ref(v_toApplicative_2087_);
v_toBind_2088_ = lean_ctor_get(v_inst_2085_, 1);
lean_inc(v_toBind_2088_);
lean_dec_ref(v_inst_2085_);
v_toPure_2089_ = lean_ctor_get(v_toApplicative_2087_, 1);
lean_inc(v_toPure_2089_);
lean_dec_ref(v_toApplicative_2087_);
v___x_2090_ = lean_box(v_pu_2082_);
v___x_2091_ = lean_box(v_t_2083_);
v___f_2092_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2092_, 0, v___x_2090_);
lean_closure_set(v___f_2092_, 1, v_arg_2086_);
lean_closure_set(v___f_2092_, 2, v___x_2091_);
lean_closure_set(v___f_2092_, 3, v_toPure_2089_);
v___x_2093_ = lean_apply_4(v_toBind_2088_, lean_box(0), lean_box(0), v_inst_2084_, v___f_2092_);
return v___x_2093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___boxed(lean_object* v_m_2094_, lean_object* v_pu_2095_, lean_object* v_t_2096_, lean_object* v_inst_2097_, lean_object* v_inst_2098_, lean_object* v_arg_2099_){
_start:
{
uint8_t v_pu_boxed_2100_; uint8_t v_t_boxed_2101_; lean_object* v_res_2102_; 
v_pu_boxed_2100_ = lean_unbox(v_pu_2095_);
v_t_boxed_2101_ = lean_unbox(v_t_2096_);
v_res_2102_ = l_Lean_Compiler_LCNF_normArg(v_m_2094_, v_pu_boxed_2100_, v_t_boxed_2101_, v_inst_2097_, v_inst_2098_, v_arg_2099_);
return v_res_2102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0(uint8_t v_pu_2103_, lean_object* v_e_2104_, uint8_t v_t_2105_, lean_object* v_toPure_2106_, lean_object* v_____do__lift_2107_){
_start:
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2108_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_2103_, v_____do__lift_2107_, v_e_2104_, v_t_2105_);
v___x_2109_ = lean_apply_2(v_toPure_2106_, lean_box(0), v___x_2108_);
return v___x_2109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed(lean_object* v_pu_2110_, lean_object* v_e_2111_, lean_object* v_t_2112_, lean_object* v_toPure_2113_, lean_object* v_____do__lift_2114_){
_start:
{
uint8_t v_pu_boxed_2115_; uint8_t v_t_boxed_2116_; lean_object* v_res_2117_; 
v_pu_boxed_2115_ = lean_unbox(v_pu_2110_);
v_t_boxed_2116_ = lean_unbox(v_t_2112_);
v_res_2117_ = l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0(v_pu_boxed_2115_, v_e_2111_, v_t_boxed_2116_, v_toPure_2113_, v_____do__lift_2114_);
lean_dec_ref(v_____do__lift_2114_);
return v_res_2117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg(uint8_t v_pu_2118_, uint8_t v_t_2119_, lean_object* v_inst_2120_, lean_object* v_inst_2121_, lean_object* v_e_2122_){
_start:
{
lean_object* v_toApplicative_2123_; lean_object* v_toBind_2124_; lean_object* v_toPure_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___f_2128_; lean_object* v___x_2129_; 
v_toApplicative_2123_ = lean_ctor_get(v_inst_2121_, 0);
lean_inc_ref(v_toApplicative_2123_);
v_toBind_2124_ = lean_ctor_get(v_inst_2121_, 1);
lean_inc(v_toBind_2124_);
lean_dec_ref(v_inst_2121_);
v_toPure_2125_ = lean_ctor_get(v_toApplicative_2123_, 1);
lean_inc(v_toPure_2125_);
lean_dec_ref(v_toApplicative_2123_);
v___x_2126_ = lean_box(v_pu_2118_);
v___x_2127_ = lean_box(v_t_2119_);
v___f_2128_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2128_, 0, v___x_2126_);
lean_closure_set(v___f_2128_, 1, v_e_2122_);
lean_closure_set(v___f_2128_, 2, v___x_2127_);
lean_closure_set(v___f_2128_, 3, v_toPure_2125_);
v___x_2129_ = lean_apply_4(v_toBind_2124_, lean_box(0), lean_box(0), v_inst_2120_, v___f_2128_);
return v___x_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___boxed(lean_object* v_pu_2130_, lean_object* v_t_2131_, lean_object* v_inst_2132_, lean_object* v_inst_2133_, lean_object* v_e_2134_){
_start:
{
uint8_t v_pu_boxed_2135_; uint8_t v_t_boxed_2136_; lean_object* v_res_2137_; 
v_pu_boxed_2135_ = lean_unbox(v_pu_2130_);
v_t_boxed_2136_ = lean_unbox(v_t_2131_);
v_res_2137_ = l_Lean_Compiler_LCNF_normLetValue___redArg(v_pu_boxed_2135_, v_t_boxed_2136_, v_inst_2132_, v_inst_2133_, v_e_2134_);
return v_res_2137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue(lean_object* v_m_2138_, uint8_t v_pu_2139_, uint8_t v_t_2140_, lean_object* v_inst_2141_, lean_object* v_inst_2142_, lean_object* v_e_2143_){
_start:
{
lean_object* v_toApplicative_2144_; lean_object* v_toBind_2145_; lean_object* v_toPure_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___f_2149_; lean_object* v___x_2150_; 
v_toApplicative_2144_ = lean_ctor_get(v_inst_2142_, 0);
lean_inc_ref(v_toApplicative_2144_);
v_toBind_2145_ = lean_ctor_get(v_inst_2142_, 1);
lean_inc(v_toBind_2145_);
lean_dec_ref(v_inst_2142_);
v_toPure_2146_ = lean_ctor_get(v_toApplicative_2144_, 1);
lean_inc(v_toPure_2146_);
lean_dec_ref(v_toApplicative_2144_);
v___x_2147_ = lean_box(v_pu_2139_);
v___x_2148_ = lean_box(v_t_2140_);
v___f_2149_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2149_, 0, v___x_2147_);
lean_closure_set(v___f_2149_, 1, v_e_2143_);
lean_closure_set(v___f_2149_, 2, v___x_2148_);
lean_closure_set(v___f_2149_, 3, v_toPure_2146_);
v___x_2150_ = lean_apply_4(v_toBind_2145_, lean_box(0), lean_box(0), v_inst_2141_, v___f_2149_);
return v___x_2150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___boxed(lean_object* v_m_2151_, lean_object* v_pu_2152_, lean_object* v_t_2153_, lean_object* v_inst_2154_, lean_object* v_inst_2155_, lean_object* v_e_2156_){
_start:
{
uint8_t v_pu_boxed_2157_; uint8_t v_t_boxed_2158_; lean_object* v_res_2159_; 
v_pu_boxed_2157_ = lean_unbox(v_pu_2152_);
v_t_boxed_2158_ = lean_unbox(v_t_2153_);
v_res_2159_ = l_Lean_Compiler_LCNF_normLetValue(v_m_2151_, v_pu_boxed_2157_, v_t_boxed_2158_, v_inst_2154_, v_inst_2155_, v_e_2156_);
return v_res_2159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExprCore(uint8_t v_pu_2160_, lean_object* v_s_2161_, lean_object* v_e_2162_, uint8_t v_translator_2163_){
_start:
{
lean_object* v___x_2164_; 
v___x_2164_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_2160_, v_s_2161_, v_translator_2163_, v_e_2162_);
return v___x_2164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExprCore___boxed(lean_object* v_pu_2165_, lean_object* v_s_2166_, lean_object* v_e_2167_, lean_object* v_translator_2168_){
_start:
{
uint8_t v_pu_boxed_2169_; uint8_t v_translator_boxed_2170_; lean_object* v_res_2171_; 
v_pu_boxed_2169_ = lean_unbox(v_pu_2165_);
v_translator_boxed_2170_ = lean_unbox(v_translator_2168_);
v_res_2171_ = l_Lean_Compiler_LCNF_normExprCore(v_pu_boxed_2169_, v_s_2166_, v_e_2167_, v_translator_boxed_2170_);
lean_dec_ref(v_s_2166_);
return v_res_2171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___lam__0(uint8_t v_pu_2172_, lean_object* v_args_2173_, uint8_t v_t_2174_, lean_object* v_toPure_2175_, lean_object* v_____do__lift_2176_){
_start:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2177_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_2172_, v_____do__lift_2176_, v_args_2173_, v_t_2174_);
v___x_2178_ = lean_apply_2(v_toPure_2175_, lean_box(0), v___x_2177_);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___lam__0___boxed(lean_object* v_pu_2179_, lean_object* v_args_2180_, lean_object* v_t_2181_, lean_object* v_toPure_2182_, lean_object* v_____do__lift_2183_){
_start:
{
uint8_t v_pu_boxed_2184_; uint8_t v_t_boxed_2185_; lean_object* v_res_2186_; 
v_pu_boxed_2184_ = lean_unbox(v_pu_2179_);
v_t_boxed_2185_ = lean_unbox(v_t_2181_);
v_res_2186_ = l_Lean_Compiler_LCNF_normArgs___redArg___lam__0(v_pu_boxed_2184_, v_args_2180_, v_t_boxed_2185_, v_toPure_2182_, v_____do__lift_2183_);
lean_dec_ref(v_____do__lift_2183_);
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg(uint8_t v_pu_2187_, uint8_t v_t_2188_, lean_object* v_inst_2189_, lean_object* v_inst_2190_, lean_object* v_args_2191_){
_start:
{
lean_object* v_toApplicative_2192_; lean_object* v_toBind_2193_; lean_object* v_toPure_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___f_2197_; lean_object* v___x_2198_; 
v_toApplicative_2192_ = lean_ctor_get(v_inst_2190_, 0);
lean_inc_ref(v_toApplicative_2192_);
v_toBind_2193_ = lean_ctor_get(v_inst_2190_, 1);
lean_inc(v_toBind_2193_);
lean_dec_ref(v_inst_2190_);
v_toPure_2194_ = lean_ctor_get(v_toApplicative_2192_, 1);
lean_inc(v_toPure_2194_);
lean_dec_ref(v_toApplicative_2192_);
v___x_2195_ = lean_box(v_pu_2187_);
v___x_2196_ = lean_box(v_t_2188_);
v___f_2197_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normArgs___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2197_, 0, v___x_2195_);
lean_closure_set(v___f_2197_, 1, v_args_2191_);
lean_closure_set(v___f_2197_, 2, v___x_2196_);
lean_closure_set(v___f_2197_, 3, v_toPure_2194_);
v___x_2198_ = lean_apply_4(v_toBind_2193_, lean_box(0), lean_box(0), v_inst_2189_, v___f_2197_);
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___boxed(lean_object* v_pu_2199_, lean_object* v_t_2200_, lean_object* v_inst_2201_, lean_object* v_inst_2202_, lean_object* v_args_2203_){
_start:
{
uint8_t v_pu_boxed_2204_; uint8_t v_t_boxed_2205_; lean_object* v_res_2206_; 
v_pu_boxed_2204_ = lean_unbox(v_pu_2199_);
v_t_boxed_2205_ = lean_unbox(v_t_2200_);
v_res_2206_ = l_Lean_Compiler_LCNF_normArgs___redArg(v_pu_boxed_2204_, v_t_boxed_2205_, v_inst_2201_, v_inst_2202_, v_args_2203_);
return v_res_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs(lean_object* v_m_2207_, uint8_t v_pu_2208_, uint8_t v_t_2209_, lean_object* v_inst_2210_, lean_object* v_inst_2211_, lean_object* v_args_2212_){
_start:
{
lean_object* v___x_2213_; 
v___x_2213_ = l_Lean_Compiler_LCNF_normArgs___redArg(v_pu_2208_, v_t_2209_, v_inst_2210_, v_inst_2211_, v_args_2212_);
return v___x_2213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___boxed(lean_object* v_m_2214_, lean_object* v_pu_2215_, lean_object* v_t_2216_, lean_object* v_inst_2217_, lean_object* v_inst_2218_, lean_object* v_args_2219_){
_start:
{
uint8_t v_pu_boxed_2220_; uint8_t v_t_boxed_2221_; lean_object* v_res_2222_; 
v_pu_boxed_2220_ = lean_unbox(v_pu_2215_);
v_t_boxed_2221_ = lean_unbox(v_t_2216_);
v_res_2222_ = l_Lean_Compiler_LCNF_normArgs(v_m_2214_, v_pu_boxed_2220_, v_t_boxed_2221_, v_inst_2217_, v_inst_2218_, v_args_2219_);
return v_res_2222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object* v_binderName_2223_, lean_object* v_a_2224_){
_start:
{
lean_object* v___x_2226_; lean_object* v_nextIdx_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v_lctx_2230_; lean_object* v_nextIdx_2231_; lean_object* v___x_2233_; uint8_t v_isShared_2234_; uint8_t v_isSharedCheck_2242_; 
v___x_2226_ = lean_st_ref_get(v_a_2224_);
v_nextIdx_2227_ = lean_ctor_get(v___x_2226_, 1);
lean_inc(v_nextIdx_2227_);
lean_dec(v___x_2226_);
v___x_2228_ = l_Lean_Name_num___override(v_binderName_2223_, v_nextIdx_2227_);
v___x_2229_ = lean_st_ref_take(v_a_2224_);
v_lctx_2230_ = lean_ctor_get(v___x_2229_, 0);
v_nextIdx_2231_ = lean_ctor_get(v___x_2229_, 1);
v_isSharedCheck_2242_ = !lean_is_exclusive(v___x_2229_);
if (v_isSharedCheck_2242_ == 0)
{
v___x_2233_ = v___x_2229_;
v_isShared_2234_ = v_isSharedCheck_2242_;
goto v_resetjp_2232_;
}
else
{
lean_inc(v_nextIdx_2231_);
lean_inc(v_lctx_2230_);
lean_dec(v___x_2229_);
v___x_2233_ = lean_box(0);
v_isShared_2234_ = v_isSharedCheck_2242_;
goto v_resetjp_2232_;
}
v_resetjp_2232_:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2238_; 
v___x_2235_ = lean_unsigned_to_nat(1u);
v___x_2236_ = lean_nat_add(v_nextIdx_2231_, v___x_2235_);
lean_dec(v_nextIdx_2231_);
if (v_isShared_2234_ == 0)
{
lean_ctor_set(v___x_2233_, 1, v___x_2236_);
v___x_2238_ = v___x_2233_;
goto v_reusejp_2237_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v_lctx_2230_);
lean_ctor_set(v_reuseFailAlloc_2241_, 1, v___x_2236_);
v___x_2238_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2237_;
}
v_reusejp_2237_:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2239_ = lean_st_ref_put(v_a_2224_, v___x_2238_);
v___x_2240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2240_, 0, v___x_2228_);
return v___x_2240_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg___boxed(lean_object* v_binderName_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_){
_start:
{
lean_object* v_res_2246_; 
v_res_2246_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_binderName_2243_, v_a_2244_);
lean_dec(v_a_2244_);
return v_res_2246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName(lean_object* v_binderName_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_){
_start:
{
lean_object* v___x_2253_; 
v___x_2253_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_binderName_2247_, v_a_2249_);
return v___x_2253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___boxed(lean_object* v_binderName_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_){
_start:
{
lean_object* v_res_2260_; 
v_res_2260_ = l_Lean_Compiler_LCNF_mkFreshBinderName(v_binderName_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_);
lean_dec(v_a_2258_);
lean_dec_ref(v_a_2257_);
lean_dec(v_a_2256_);
lean_dec_ref(v_a_2255_);
return v_res_2260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(lean_object* v_binderName_2261_, lean_object* v_baseName_2262_, lean_object* v_a_2263_){
_start:
{
uint8_t v___x_2265_; 
v___x_2265_ = l_Lean_Name_isAnonymous(v_binderName_2261_);
if (v___x_2265_ == 0)
{
lean_object* v___x_2266_; 
lean_dec(v_baseName_2262_);
v___x_2266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2266_, 0, v_binderName_2261_);
return v___x_2266_;
}
else
{
lean_object* v___x_2267_; 
lean_dec(v_binderName_2261_);
v___x_2267_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_baseName_2262_, v_a_2263_);
return v___x_2267_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg___boxed(lean_object* v_binderName_2268_, lean_object* v_baseName_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_){
_start:
{
lean_object* v_res_2272_; 
v_res_2272_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2268_, v_baseName_2269_, v_a_2270_);
lean_dec(v_a_2270_);
return v_res_2272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous(lean_object* v_binderName_2273_, lean_object* v_baseName_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_){
_start:
{
lean_object* v___x_2280_; 
v___x_2280_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2273_, v_baseName_2274_, v_a_2276_);
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___boxed(lean_object* v_binderName_2281_, lean_object* v_baseName_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_){
_start:
{
lean_object* v_res_2288_; 
v_res_2288_ = l_Lean_Compiler_LCNF_ensureNotAnonymous(v_binderName_2281_, v_baseName_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_);
lean_dec(v_a_2286_);
lean_dec_ref(v_a_2285_);
lean_dec(v_a_2284_);
lean_dec_ref(v_a_2283_);
return v_res_2288_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(lean_object* v___y_2289_){
_start:
{
lean_object* v___x_2291_; lean_object* v_ngen_2292_; lean_object* v_namePrefix_2293_; lean_object* v_idx_2294_; lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2324_; 
v___x_2291_ = lean_st_ref_get(v___y_2289_);
v_ngen_2292_ = lean_ctor_get(v___x_2291_, 2);
lean_inc_ref(v_ngen_2292_);
lean_dec(v___x_2291_);
v_namePrefix_2293_ = lean_ctor_get(v_ngen_2292_, 0);
v_idx_2294_ = lean_ctor_get(v_ngen_2292_, 1);
v_isSharedCheck_2324_ = !lean_is_exclusive(v_ngen_2292_);
if (v_isSharedCheck_2324_ == 0)
{
v___x_2296_ = v_ngen_2292_;
v_isShared_2297_ = v_isSharedCheck_2324_;
goto v_resetjp_2295_;
}
else
{
lean_inc(v_idx_2294_);
lean_inc(v_namePrefix_2293_);
lean_dec(v_ngen_2292_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2324_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
lean_object* v_r_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2302_; 
lean_inc(v_idx_2294_);
lean_inc(v_namePrefix_2293_);
v_r_2298_ = l_Lean_Name_num___override(v_namePrefix_2293_, v_idx_2294_);
v___x_2299_ = lean_unsigned_to_nat(1u);
v___x_2300_ = lean_nat_add(v_idx_2294_, v___x_2299_);
lean_dec(v_idx_2294_);
if (v_isShared_2297_ == 0)
{
lean_ctor_set(v___x_2296_, 1, v___x_2300_);
v___x_2302_ = v___x_2296_;
goto v_reusejp_2301_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v_namePrefix_2293_);
lean_ctor_set(v_reuseFailAlloc_2323_, 1, v___x_2300_);
v___x_2302_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2301_;
}
v_reusejp_2301_:
{
lean_object* v___x_2303_; lean_object* v_env_2304_; lean_object* v_nextMacroScope_2305_; lean_object* v_auxDeclNGen_2306_; lean_object* v_traceState_2307_; lean_object* v_cache_2308_; lean_object* v_recordedDeps_2309_; lean_object* v_messages_2310_; lean_object* v_infoState_2311_; lean_object* v_snapshotTasks_2312_; lean_object* v___x_2314_; uint8_t v_isShared_2315_; uint8_t v_isSharedCheck_2321_; 
v___x_2303_ = lean_st_ref_take(v___y_2289_);
v_env_2304_ = lean_ctor_get(v___x_2303_, 0);
v_nextMacroScope_2305_ = lean_ctor_get(v___x_2303_, 1);
v_auxDeclNGen_2306_ = lean_ctor_get(v___x_2303_, 3);
v_traceState_2307_ = lean_ctor_get(v___x_2303_, 4);
v_cache_2308_ = lean_ctor_get(v___x_2303_, 5);
v_recordedDeps_2309_ = lean_ctor_get(v___x_2303_, 6);
v_messages_2310_ = lean_ctor_get(v___x_2303_, 7);
v_infoState_2311_ = lean_ctor_get(v___x_2303_, 8);
v_snapshotTasks_2312_ = lean_ctor_get(v___x_2303_, 9);
v_isSharedCheck_2321_ = !lean_is_exclusive(v___x_2303_);
if (v_isSharedCheck_2321_ == 0)
{
lean_object* v_unused_2322_; 
v_unused_2322_ = lean_ctor_get(v___x_2303_, 2);
lean_dec(v_unused_2322_);
v___x_2314_ = v___x_2303_;
v_isShared_2315_ = v_isSharedCheck_2321_;
goto v_resetjp_2313_;
}
else
{
lean_inc(v_snapshotTasks_2312_);
lean_inc(v_infoState_2311_);
lean_inc(v_messages_2310_);
lean_inc(v_recordedDeps_2309_);
lean_inc(v_cache_2308_);
lean_inc(v_traceState_2307_);
lean_inc(v_auxDeclNGen_2306_);
lean_inc(v_nextMacroScope_2305_);
lean_inc(v_env_2304_);
lean_dec(v___x_2303_);
v___x_2314_ = lean_box(0);
v_isShared_2315_ = v_isSharedCheck_2321_;
goto v_resetjp_2313_;
}
v_resetjp_2313_:
{
lean_object* v___x_2317_; 
if (v_isShared_2315_ == 0)
{
lean_ctor_set(v___x_2314_, 2, v___x_2302_);
v___x_2317_ = v___x_2314_;
goto v_reusejp_2316_;
}
else
{
lean_object* v_reuseFailAlloc_2320_; 
v_reuseFailAlloc_2320_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2320_, 0, v_env_2304_);
lean_ctor_set(v_reuseFailAlloc_2320_, 1, v_nextMacroScope_2305_);
lean_ctor_set(v_reuseFailAlloc_2320_, 2, v___x_2302_);
lean_ctor_set(v_reuseFailAlloc_2320_, 3, v_auxDeclNGen_2306_);
lean_ctor_set(v_reuseFailAlloc_2320_, 4, v_traceState_2307_);
lean_ctor_set(v_reuseFailAlloc_2320_, 5, v_cache_2308_);
lean_ctor_set(v_reuseFailAlloc_2320_, 6, v_recordedDeps_2309_);
lean_ctor_set(v_reuseFailAlloc_2320_, 7, v_messages_2310_);
lean_ctor_set(v_reuseFailAlloc_2320_, 8, v_infoState_2311_);
lean_ctor_set(v_reuseFailAlloc_2320_, 9, v_snapshotTasks_2312_);
v___x_2317_ = v_reuseFailAlloc_2320_;
goto v_reusejp_2316_;
}
v_reusejp_2316_:
{
lean_object* v___x_2318_; lean_object* v___x_2319_; 
v___x_2318_ = lean_st_ref_put(v___y_2289_, v___x_2317_);
v___x_2319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2319_, 0, v_r_2298_);
return v___x_2319_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg___boxed(lean_object* v___y_2325_, lean_object* v___y_2326_){
_start:
{
lean_object* v_res_2327_; 
v_res_2327_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(v___y_2325_);
lean_dec(v___y_2325_);
return v_res_2327_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_){
_start:
{
lean_object* v___x_2333_; lean_object* v_a_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2341_; 
v___x_2333_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(v___y_2331_);
v_a_2334_ = lean_ctor_get(v___x_2333_, 0);
v_isSharedCheck_2341_ = !lean_is_exclusive(v___x_2333_);
if (v_isSharedCheck_2341_ == 0)
{
v___x_2336_ = v___x_2333_;
v_isShared_2337_ = v_isSharedCheck_2341_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_a_2334_);
lean_dec(v___x_2333_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2341_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
lean_object* v___x_2339_; 
if (v_isShared_2337_ == 0)
{
v___x_2339_ = v___x_2336_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2340_; 
v_reuseFailAlloc_2340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2340_, 0, v_a_2334_);
v___x_2339_ = v_reuseFailAlloc_2340_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
return v___x_2339_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0___boxed(lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_){
_start:
{
lean_object* v_res_2347_; 
v_res_2347_ = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v___y_2342_, v___y_2343_, v___y_2344_, v___y_2345_);
lean_dec(v___y_2345_);
lean_dec_ref(v___y_2344_);
lean_dec(v___y_2343_);
lean_dec_ref(v___y_2342_);
return v_res_2347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkParam(uint8_t v_pu_2351_, lean_object* v_binderName_2352_, lean_object* v_type_2353_, uint8_t v_borrow_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_){
_start:
{
lean_object* v___x_2360_; 
v___x_2360_ = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v_a_2355_, v_a_2356_, v_a_2357_, v_a_2358_);
if (lean_obj_tag(v___x_2360_) == 0)
{
lean_object* v_a_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v_a_2364_; lean_object* v___x_2366_; uint8_t v_isShared_2367_; uint8_t v_isSharedCheck_2384_; 
v_a_2361_ = lean_ctor_get(v___x_2360_, 0);
lean_inc(v_a_2361_);
lean_dec_ref_known(v___x_2360_, 1);
v___x_2362_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkParam___closed__1));
v___x_2363_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2352_, v___x_2362_, v_a_2356_);
v_a_2364_ = lean_ctor_get(v___x_2363_, 0);
v_isSharedCheck_2384_ = !lean_is_exclusive(v___x_2363_);
if (v_isSharedCheck_2384_ == 0)
{
v___x_2366_ = v___x_2363_;
v_isShared_2367_ = v_isSharedCheck_2384_;
goto v_resetjp_2365_;
}
else
{
lean_inc(v_a_2364_);
lean_dec(v___x_2363_);
v___x_2366_ = lean_box(0);
v_isShared_2367_ = v_isSharedCheck_2384_;
goto v_resetjp_2365_;
}
v_resetjp_2365_:
{
lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v_lctx_2370_; lean_object* v_nextIdx_2371_; lean_object* v___x_2373_; uint8_t v_isShared_2374_; uint8_t v_isSharedCheck_2383_; 
v___x_2368_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2368_, 0, v_a_2361_);
lean_ctor_set(v___x_2368_, 1, v_a_2364_);
lean_ctor_set(v___x_2368_, 2, v_type_2353_);
lean_ctor_set_uint8(v___x_2368_, sizeof(void*)*3, v_borrow_2354_);
v___x_2369_ = lean_st_ref_take(v_a_2356_);
v_lctx_2370_ = lean_ctor_get(v___x_2369_, 0);
v_nextIdx_2371_ = lean_ctor_get(v___x_2369_, 1);
v_isSharedCheck_2383_ = !lean_is_exclusive(v___x_2369_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2373_ = v___x_2369_;
v_isShared_2374_ = v_isSharedCheck_2383_;
goto v_resetjp_2372_;
}
else
{
lean_inc(v_nextIdx_2371_);
lean_inc(v_lctx_2370_);
lean_dec(v___x_2369_);
v___x_2373_ = lean_box(0);
v_isShared_2374_ = v_isSharedCheck_2383_;
goto v_resetjp_2372_;
}
v_resetjp_2372_:
{
lean_object* v___x_2375_; lean_object* v___x_2377_; 
lean_inc_ref(v___x_2368_);
v___x_2375_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_2351_, v_lctx_2370_, v___x_2368_);
if (v_isShared_2374_ == 0)
{
lean_ctor_set(v___x_2373_, 0, v___x_2375_);
v___x_2377_ = v___x_2373_;
goto v_reusejp_2376_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v___x_2375_);
lean_ctor_set(v_reuseFailAlloc_2382_, 1, v_nextIdx_2371_);
v___x_2377_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2376_;
}
v_reusejp_2376_:
{
lean_object* v___x_2378_; lean_object* v___x_2380_; 
v___x_2378_ = lean_st_ref_put(v_a_2356_, v___x_2377_);
if (v_isShared_2367_ == 0)
{
lean_ctor_set(v___x_2366_, 0, v___x_2368_);
v___x_2380_ = v___x_2366_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2381_; 
v_reuseFailAlloc_2381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2381_, 0, v___x_2368_);
v___x_2380_ = v_reuseFailAlloc_2381_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
return v___x_2380_;
}
}
}
}
}
else
{
lean_object* v_a_2385_; lean_object* v___x_2387_; uint8_t v_isShared_2388_; uint8_t v_isSharedCheck_2392_; 
lean_dec_ref(v_type_2353_);
lean_dec(v_binderName_2352_);
v_a_2385_ = lean_ctor_get(v___x_2360_, 0);
v_isSharedCheck_2392_ = !lean_is_exclusive(v___x_2360_);
if (v_isSharedCheck_2392_ == 0)
{
v___x_2387_ = v___x_2360_;
v_isShared_2388_ = v_isSharedCheck_2392_;
goto v_resetjp_2386_;
}
else
{
lean_inc(v_a_2385_);
lean_dec(v___x_2360_);
v___x_2387_ = lean_box(0);
v_isShared_2388_ = v_isSharedCheck_2392_;
goto v_resetjp_2386_;
}
v_resetjp_2386_:
{
lean_object* v___x_2390_; 
if (v_isShared_2388_ == 0)
{
v___x_2390_ = v___x_2387_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v_a_2385_);
v___x_2390_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
return v___x_2390_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkParam___boxed(lean_object* v_pu_2393_, lean_object* v_binderName_2394_, lean_object* v_type_2395_, lean_object* v_borrow_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_){
_start:
{
uint8_t v_pu_boxed_2402_; uint8_t v_borrow_boxed_2403_; lean_object* v_res_2404_; 
v_pu_boxed_2402_ = lean_unbox(v_pu_2393_);
v_borrow_boxed_2403_ = lean_unbox(v_borrow_2396_);
v_res_2404_ = l_Lean_Compiler_LCNF_mkParam(v_pu_boxed_2402_, v_binderName_2394_, v_type_2395_, v_borrow_boxed_2403_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_);
lean_dec(v_a_2400_);
lean_dec_ref(v_a_2399_);
lean_dec(v_a_2398_);
lean_dec_ref(v_a_2397_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0(lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_){
_start:
{
lean_object* v___x_2410_; 
v___x_2410_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(v___y_2408_);
return v___x_2410_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___boxed(lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
lean_object* v_res_2416_; 
v_res_2416_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0(v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_);
lean_dec(v___y_2414_);
lean_dec_ref(v___y_2413_);
lean_dec(v___y_2412_);
lean_dec_ref(v___y_2411_);
return v_res_2416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDecl(uint8_t v_pu_2420_, lean_object* v_binderName_2421_, lean_object* v_type_2422_, lean_object* v_value_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_){
_start:
{
lean_object* v___x_2429_; 
v___x_2429_ = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_);
if (lean_obj_tag(v___x_2429_) == 0)
{
lean_object* v_a_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v_a_2433_; lean_object* v___x_2435_; uint8_t v_isShared_2436_; uint8_t v_isSharedCheck_2453_; 
v_a_2430_ = lean_ctor_get(v___x_2429_, 0);
lean_inc(v_a_2430_);
lean_dec_ref_known(v___x_2429_, 1);
v___x_2431_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkLetDecl___closed__1));
v___x_2432_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2421_, v___x_2431_, v_a_2425_);
v_a_2433_ = lean_ctor_get(v___x_2432_, 0);
v_isSharedCheck_2453_ = !lean_is_exclusive(v___x_2432_);
if (v_isSharedCheck_2453_ == 0)
{
v___x_2435_ = v___x_2432_;
v_isShared_2436_ = v_isSharedCheck_2453_;
goto v_resetjp_2434_;
}
else
{
lean_inc(v_a_2433_);
lean_dec(v___x_2432_);
v___x_2435_ = lean_box(0);
v_isShared_2436_ = v_isSharedCheck_2453_;
goto v_resetjp_2434_;
}
v_resetjp_2434_:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v_lctx_2439_; lean_object* v_nextIdx_2440_; lean_object* v___x_2442_; uint8_t v_isShared_2443_; uint8_t v_isSharedCheck_2452_; 
v___x_2437_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2437_, 0, v_a_2430_);
lean_ctor_set(v___x_2437_, 1, v_a_2433_);
lean_ctor_set(v___x_2437_, 2, v_type_2422_);
lean_ctor_set(v___x_2437_, 3, v_value_2423_);
v___x_2438_ = lean_st_ref_take(v_a_2425_);
v_lctx_2439_ = lean_ctor_get(v___x_2438_, 0);
v_nextIdx_2440_ = lean_ctor_get(v___x_2438_, 1);
v_isSharedCheck_2452_ = !lean_is_exclusive(v___x_2438_);
if (v_isSharedCheck_2452_ == 0)
{
v___x_2442_ = v___x_2438_;
v_isShared_2443_ = v_isSharedCheck_2452_;
goto v_resetjp_2441_;
}
else
{
lean_inc(v_nextIdx_2440_);
lean_inc(v_lctx_2439_);
lean_dec(v___x_2438_);
v___x_2442_ = lean_box(0);
v_isShared_2443_ = v_isSharedCheck_2452_;
goto v_resetjp_2441_;
}
v_resetjp_2441_:
{
lean_object* v___x_2444_; lean_object* v___x_2446_; 
lean_inc_ref(v___x_2437_);
v___x_2444_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v_pu_2420_, v_lctx_2439_, v___x_2437_);
if (v_isShared_2443_ == 0)
{
lean_ctor_set(v___x_2442_, 0, v___x_2444_);
v___x_2446_ = v___x_2442_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2451_; 
v_reuseFailAlloc_2451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2451_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2451_, 1, v_nextIdx_2440_);
v___x_2446_ = v_reuseFailAlloc_2451_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
lean_object* v___x_2447_; lean_object* v___x_2449_; 
v___x_2447_ = lean_st_ref_put(v_a_2425_, v___x_2446_);
if (v_isShared_2436_ == 0)
{
lean_ctor_set(v___x_2435_, 0, v___x_2437_);
v___x_2449_ = v___x_2435_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v___x_2437_);
v___x_2449_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
return v___x_2449_;
}
}
}
}
}
else
{
lean_object* v_a_2454_; lean_object* v___x_2456_; uint8_t v_isShared_2457_; uint8_t v_isSharedCheck_2461_; 
lean_dec(v_value_2423_);
lean_dec_ref(v_type_2422_);
lean_dec(v_binderName_2421_);
v_a_2454_ = lean_ctor_get(v___x_2429_, 0);
v_isSharedCheck_2461_ = !lean_is_exclusive(v___x_2429_);
if (v_isSharedCheck_2461_ == 0)
{
v___x_2456_ = v___x_2429_;
v_isShared_2457_ = v_isSharedCheck_2461_;
goto v_resetjp_2455_;
}
else
{
lean_inc(v_a_2454_);
lean_dec(v___x_2429_);
v___x_2456_ = lean_box(0);
v_isShared_2457_ = v_isSharedCheck_2461_;
goto v_resetjp_2455_;
}
v_resetjp_2455_:
{
lean_object* v___x_2459_; 
if (v_isShared_2457_ == 0)
{
v___x_2459_ = v___x_2456_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v_a_2454_);
v___x_2459_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
return v___x_2459_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDecl___boxed(lean_object* v_pu_2462_, lean_object* v_binderName_2463_, lean_object* v_type_2464_, lean_object* v_value_2465_, lean_object* v_a_2466_, lean_object* v_a_2467_, lean_object* v_a_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_){
_start:
{
uint8_t v_pu_boxed_2471_; lean_object* v_res_2472_; 
v_pu_boxed_2471_ = lean_unbox(v_pu_2462_);
v_res_2472_ = l_Lean_Compiler_LCNF_mkLetDecl(v_pu_boxed_2471_, v_binderName_2463_, v_type_2464_, v_value_2465_, v_a_2466_, v_a_2467_, v_a_2468_, v_a_2469_);
lean_dec(v_a_2469_);
lean_dec_ref(v_a_2468_);
lean_dec(v_a_2467_);
lean_dec_ref(v_a_2466_);
return v_res_2472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFunDecl(uint8_t v_pu_2476_, lean_object* v_binderName_2477_, lean_object* v_type_2478_, lean_object* v_params_2479_, lean_object* v_value_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_){
_start:
{
lean_object* v___x_2486_; 
v___x_2486_ = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_);
if (lean_obj_tag(v___x_2486_) == 0)
{
lean_object* v_a_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v_a_2490_; lean_object* v___x_2492_; uint8_t v_isShared_2493_; uint8_t v_isSharedCheck_2510_; 
v_a_2487_ = lean_ctor_get(v___x_2486_, 0);
lean_inc(v_a_2487_);
lean_dec_ref_known(v___x_2486_, 1);
v___x_2488_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkFunDecl___closed__1));
v___x_2489_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2477_, v___x_2488_, v_a_2482_);
v_a_2490_ = lean_ctor_get(v___x_2489_, 0);
v_isSharedCheck_2510_ = !lean_is_exclusive(v___x_2489_);
if (v_isSharedCheck_2510_ == 0)
{
v___x_2492_ = v___x_2489_;
v_isShared_2493_ = v_isSharedCheck_2510_;
goto v_resetjp_2491_;
}
else
{
lean_inc(v_a_2490_);
lean_dec(v___x_2489_);
v___x_2492_ = lean_box(0);
v_isShared_2493_ = v_isSharedCheck_2510_;
goto v_resetjp_2491_;
}
v_resetjp_2491_:
{
lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v_lctx_2496_; lean_object* v_nextIdx_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2509_; 
v___x_2494_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2494_, 0, v_a_2487_);
lean_ctor_set(v___x_2494_, 1, v_a_2490_);
lean_ctor_set(v___x_2494_, 2, v_params_2479_);
lean_ctor_set(v___x_2494_, 3, v_type_2478_);
lean_ctor_set(v___x_2494_, 4, v_value_2480_);
v___x_2495_ = lean_st_ref_take(v_a_2482_);
v_lctx_2496_ = lean_ctor_get(v___x_2495_, 0);
v_nextIdx_2497_ = lean_ctor_get(v___x_2495_, 1);
v_isSharedCheck_2509_ = !lean_is_exclusive(v___x_2495_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2499_ = v___x_2495_;
v_isShared_2500_ = v_isSharedCheck_2509_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_nextIdx_2497_);
lean_inc(v_lctx_2496_);
lean_dec(v___x_2495_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2509_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v___x_2501_; lean_object* v___x_2503_; 
lean_inc_ref(v___x_2494_);
v___x_2501_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v_pu_2476_, v_lctx_2496_, v___x_2494_);
if (v_isShared_2500_ == 0)
{
lean_ctor_set(v___x_2499_, 0, v___x_2501_);
v___x_2503_ = v___x_2499_;
goto v_reusejp_2502_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v___x_2501_);
lean_ctor_set(v_reuseFailAlloc_2508_, 1, v_nextIdx_2497_);
v___x_2503_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2502_;
}
v_reusejp_2502_:
{
lean_object* v___x_2504_; lean_object* v___x_2506_; 
v___x_2504_ = lean_st_ref_put(v_a_2482_, v___x_2503_);
if (v_isShared_2493_ == 0)
{
lean_ctor_set(v___x_2492_, 0, v___x_2494_);
v___x_2506_ = v___x_2492_;
goto v_reusejp_2505_;
}
else
{
lean_object* v_reuseFailAlloc_2507_; 
v_reuseFailAlloc_2507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2507_, 0, v___x_2494_);
v___x_2506_ = v_reuseFailAlloc_2507_;
goto v_reusejp_2505_;
}
v_reusejp_2505_:
{
return v___x_2506_;
}
}
}
}
}
else
{
lean_object* v_a_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2518_; 
lean_dec_ref(v_value_2480_);
lean_dec_ref(v_params_2479_);
lean_dec_ref(v_type_2478_);
lean_dec(v_binderName_2477_);
v_a_2511_ = lean_ctor_get(v___x_2486_, 0);
v_isSharedCheck_2518_ = !lean_is_exclusive(v___x_2486_);
if (v_isSharedCheck_2518_ == 0)
{
v___x_2513_ = v___x_2486_;
v_isShared_2514_ = v_isSharedCheck_2518_;
goto v_resetjp_2512_;
}
else
{
lean_inc(v_a_2511_);
lean_dec(v___x_2486_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2518_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
lean_object* v___x_2516_; 
if (v_isShared_2514_ == 0)
{
v___x_2516_ = v___x_2513_;
goto v_reusejp_2515_;
}
else
{
lean_object* v_reuseFailAlloc_2517_; 
v_reuseFailAlloc_2517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2517_, 0, v_a_2511_);
v___x_2516_ = v_reuseFailAlloc_2517_;
goto v_reusejp_2515_;
}
v_reusejp_2515_:
{
return v___x_2516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFunDecl___boxed(lean_object* v_pu_2519_, lean_object* v_binderName_2520_, lean_object* v_type_2521_, lean_object* v_params_2522_, lean_object* v_value_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_){
_start:
{
uint8_t v_pu_boxed_2529_; lean_object* v_res_2530_; 
v_pu_boxed_2529_ = lean_unbox(v_pu_2519_);
v_res_2530_ = l_Lean_Compiler_LCNF_mkFunDecl(v_pu_boxed_2529_, v_binderName_2520_, v_type_2521_, v_params_2522_, v_value_2523_, v_a_2524_, v_a_2525_, v_a_2526_, v_a_2527_);
lean_dec(v_a_2527_);
lean_dec_ref(v_a_2526_);
lean_dec(v_a_2525_);
lean_dec_ref(v_a_2524_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDeclErased(uint8_t v_pu_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_){
_start:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v_a_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2537_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkLetDecl___closed__1));
v___x_2538_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_2537_, v_a_2533_);
v_a_2539_ = lean_ctor_get(v___x_2538_, 0);
lean_inc(v_a_2539_);
lean_dec_ref(v___x_2538_);
v___x_2540_ = l_Lean_Compiler_LCNF_erasedExpr;
v___x_2541_ = lean_box(1);
v___x_2542_ = l_Lean_Compiler_LCNF_mkLetDecl(v_pu_2531_, v_a_2539_, v___x_2540_, v___x_2541_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_);
return v___x_2542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDeclErased___boxed(lean_object* v_pu_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_){
_start:
{
uint8_t v_pu_boxed_2549_; lean_object* v_res_2550_; 
v_pu_boxed_2549_ = lean_unbox(v_pu_2543_);
v_res_2550_ = l_Lean_Compiler_LCNF_mkLetDeclErased(v_pu_boxed_2549_, v_a_2544_, v_a_2545_, v_a_2546_, v_a_2547_);
lean_dec(v_a_2547_);
lean_dec_ref(v_a_2546_);
lean_dec(v_a_2545_);
lean_dec_ref(v_a_2544_);
return v_res_2550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkReturnErased(uint8_t v_pu_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_){
_start:
{
lean_object* v___x_2557_; 
v___x_2557_ = l_Lean_Compiler_LCNF_mkLetDeclErased(v_pu_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_);
if (lean_obj_tag(v___x_2557_) == 0)
{
lean_object* v_a_2558_; lean_object* v___x_2560_; uint8_t v_isShared_2561_; uint8_t v_isSharedCheck_2568_; 
v_a_2558_ = lean_ctor_get(v___x_2557_, 0);
v_isSharedCheck_2568_ = !lean_is_exclusive(v___x_2557_);
if (v_isSharedCheck_2568_ == 0)
{
v___x_2560_ = v___x_2557_;
v_isShared_2561_ = v_isSharedCheck_2568_;
goto v_resetjp_2559_;
}
else
{
lean_inc(v_a_2558_);
lean_dec(v___x_2557_);
v___x_2560_ = lean_box(0);
v_isShared_2561_ = v_isSharedCheck_2568_;
goto v_resetjp_2559_;
}
v_resetjp_2559_:
{
lean_object* v_fvarId_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2566_; 
v_fvarId_2562_ = lean_ctor_get(v_a_2558_, 0);
lean_inc(v_fvarId_2562_);
v___x_2563_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_2563_, 0, v_fvarId_2562_);
v___x_2564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2564_, 0, v_a_2558_);
lean_ctor_set(v___x_2564_, 1, v___x_2563_);
if (v_isShared_2561_ == 0)
{
lean_ctor_set(v___x_2560_, 0, v___x_2564_);
v___x_2566_ = v___x_2560_;
goto v_reusejp_2565_;
}
else
{
lean_object* v_reuseFailAlloc_2567_; 
v_reuseFailAlloc_2567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2567_, 0, v___x_2564_);
v___x_2566_ = v_reuseFailAlloc_2567_;
goto v_reusejp_2565_;
}
v_reusejp_2565_:
{
return v___x_2566_;
}
}
}
else
{
lean_object* v_a_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_2576_; 
v_a_2569_ = lean_ctor_get(v___x_2557_, 0);
v_isSharedCheck_2576_ = !lean_is_exclusive(v___x_2557_);
if (v_isSharedCheck_2576_ == 0)
{
v___x_2571_ = v___x_2557_;
v_isShared_2572_ = v_isSharedCheck_2576_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_a_2569_);
lean_dec(v___x_2557_);
v___x_2571_ = lean_box(0);
v_isShared_2572_ = v_isSharedCheck_2576_;
goto v_resetjp_2570_;
}
v_resetjp_2570_:
{
lean_object* v___x_2574_; 
if (v_isShared_2572_ == 0)
{
v___x_2574_ = v___x_2571_;
goto v_reusejp_2573_;
}
else
{
lean_object* v_reuseFailAlloc_2575_; 
v_reuseFailAlloc_2575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2575_, 0, v_a_2569_);
v___x_2574_ = v_reuseFailAlloc_2575_;
goto v_reusejp_2573_;
}
v_reusejp_2573_:
{
return v___x_2574_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkReturnErased___boxed(lean_object* v_pu_2577_, lean_object* v_a_2578_, lean_object* v_a_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_){
_start:
{
uint8_t v_pu_boxed_2583_; lean_object* v_res_2584_; 
v_pu_boxed_2583_ = lean_unbox(v_pu_2577_);
v_res_2584_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_boxed_2583_, v_a_2578_, v_a_2579_, v_a_2580_, v_a_2581_);
lean_dec(v_a_2581_);
lean_dec_ref(v_a_2580_);
lean_dec(v_a_2579_);
lean_dec_ref(v_a_2578_);
return v_res_2584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(uint8_t v_pu_2585_, lean_object* v_p_2586_, lean_object* v_type_2587_, lean_object* v_a_2588_){
_start:
{
lean_object* v_fvarId_2590_; lean_object* v_binderName_2591_; lean_object* v_type_2592_; uint8_t v_borrow_2593_; size_t v___x_2594_; size_t v___x_2595_; uint8_t v___x_2596_; 
v_fvarId_2590_ = lean_ctor_get(v_p_2586_, 0);
v_binderName_2591_ = lean_ctor_get(v_p_2586_, 1);
v_type_2592_ = lean_ctor_get(v_p_2586_, 2);
v_borrow_2593_ = lean_ctor_get_uint8(v_p_2586_, sizeof(void*)*3);
v___x_2594_ = lean_ptr_addr(v_type_2587_);
v___x_2595_ = lean_ptr_addr(v_type_2592_);
v___x_2596_ = lean_usize_dec_eq(v___x_2594_, v___x_2595_);
if (v___x_2596_ == 0)
{
lean_object* v___x_2598_; uint8_t v_isShared_2599_; uint8_t v_isSharedCheck_2616_; 
lean_inc(v_binderName_2591_);
lean_inc(v_fvarId_2590_);
v_isSharedCheck_2616_ = !lean_is_exclusive(v_p_2586_);
if (v_isSharedCheck_2616_ == 0)
{
lean_object* v_unused_2617_; lean_object* v_unused_2618_; lean_object* v_unused_2619_; 
v_unused_2617_ = lean_ctor_get(v_p_2586_, 2);
lean_dec(v_unused_2617_);
v_unused_2618_ = lean_ctor_get(v_p_2586_, 1);
lean_dec(v_unused_2618_);
v_unused_2619_ = lean_ctor_get(v_p_2586_, 0);
lean_dec(v_unused_2619_);
v___x_2598_ = v_p_2586_;
v_isShared_2599_ = v_isSharedCheck_2616_;
goto v_resetjp_2597_;
}
else
{
lean_dec(v_p_2586_);
v___x_2598_ = lean_box(0);
v_isShared_2599_ = v_isSharedCheck_2616_;
goto v_resetjp_2597_;
}
v_resetjp_2597_:
{
lean_object* v_p_2601_; 
if (v_isShared_2599_ == 0)
{
lean_ctor_set(v___x_2598_, 2, v_type_2587_);
v_p_2601_ = v___x_2598_;
goto v_reusejp_2600_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v_fvarId_2590_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v_binderName_2591_);
lean_ctor_set(v_reuseFailAlloc_2615_, 2, v_type_2587_);
lean_ctor_set_uint8(v_reuseFailAlloc_2615_, sizeof(void*)*3, v_borrow_2593_);
v_p_2601_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2600_;
}
v_reusejp_2600_:
{
lean_object* v___x_2602_; lean_object* v_lctx_2603_; lean_object* v_nextIdx_2604_; lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2614_; 
v___x_2602_ = lean_st_ref_take(v_a_2588_);
v_lctx_2603_ = lean_ctor_get(v___x_2602_, 0);
v_nextIdx_2604_ = lean_ctor_get(v___x_2602_, 1);
v_isSharedCheck_2614_ = !lean_is_exclusive(v___x_2602_);
if (v_isSharedCheck_2614_ == 0)
{
v___x_2606_ = v___x_2602_;
v_isShared_2607_ = v_isSharedCheck_2614_;
goto v_resetjp_2605_;
}
else
{
lean_inc(v_nextIdx_2604_);
lean_inc(v_lctx_2603_);
lean_dec(v___x_2602_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2614_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v___x_2608_; lean_object* v___x_2610_; 
lean_inc_ref(v_p_2601_);
v___x_2608_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_2585_, v_lctx_2603_, v_p_2601_);
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 0, v___x_2608_);
v___x_2610_ = v___x_2606_;
goto v_reusejp_2609_;
}
else
{
lean_object* v_reuseFailAlloc_2613_; 
v_reuseFailAlloc_2613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2613_, 0, v___x_2608_);
lean_ctor_set(v_reuseFailAlloc_2613_, 1, v_nextIdx_2604_);
v___x_2610_ = v_reuseFailAlloc_2613_;
goto v_reusejp_2609_;
}
v_reusejp_2609_:
{
lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2611_ = lean_st_ref_put(v_a_2588_, v___x_2610_);
v___x_2612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2612_, 0, v_p_2601_);
return v___x_2612_;
}
}
}
}
}
else
{
lean_object* v___x_2620_; 
lean_dec_ref(v_type_2587_);
v___x_2620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2620_, 0, v_p_2586_);
return v___x_2620_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg___boxed(lean_object* v_pu_2621_, lean_object* v_p_2622_, lean_object* v_type_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_){
_start:
{
uint8_t v_pu_boxed_2626_; lean_object* v_res_2627_; 
v_pu_boxed_2626_ = lean_unbox(v_pu_2621_);
v_res_2627_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_boxed_2626_, v_p_2622_, v_type_2623_, v_a_2624_);
lean_dec(v_a_2624_);
return v_res_2627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp(uint8_t v_pu_2628_, lean_object* v_p_2629_, lean_object* v_type_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_){
_start:
{
lean_object* v___x_2636_; 
v___x_2636_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_2628_, v_p_2629_, v_type_2630_, v_a_2632_);
return v___x_2636_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed(lean_object* v_pu_2637_, lean_object* v_p_2638_, lean_object* v_type_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_){
_start:
{
uint8_t v_pu_boxed_2645_; lean_object* v_res_2646_; 
v_pu_boxed_2645_ = lean_unbox(v_pu_2637_);
v_res_2646_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp(v_pu_boxed_2645_, v_p_2638_, v_type_2639_, v_a_2640_, v_a_2641_, v_a_2642_, v_a_2643_);
lean_dec(v_a_2643_);
lean_dec_ref(v_a_2642_);
lean_dec(v_a_2641_);
lean_dec_ref(v_a_2640_);
return v_res_2646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(uint8_t v_pu_2647_, lean_object* v_p_2648_, uint8_t v_borrow_2649_, lean_object* v_a_2650_){
_start:
{
lean_object* v_fvarId_2652_; lean_object* v_binderName_2653_; lean_object* v_type_2654_; uint8_t v_borrow_2655_; 
v_fvarId_2652_ = lean_ctor_get(v_p_2648_, 0);
v_binderName_2653_ = lean_ctor_get(v_p_2648_, 1);
v_type_2654_ = lean_ctor_get(v_p_2648_, 2);
v_borrow_2655_ = lean_ctor_get_uint8(v_p_2648_, sizeof(void*)*3);
if (v_borrow_2655_ == 0)
{
if (v_borrow_2649_ == 0)
{
lean_object* v___x_2671_; 
v___x_2671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2671_, 0, v_p_2648_);
return v___x_2671_;
}
else
{
lean_inc_ref(v_type_2654_);
lean_inc(v_binderName_2653_);
lean_inc(v_fvarId_2652_);
lean_dec_ref(v_p_2648_);
goto v___jp_2656_;
}
}
else
{
if (v_borrow_2649_ == 0)
{
lean_inc_ref(v_type_2654_);
lean_inc(v_binderName_2653_);
lean_inc(v_fvarId_2652_);
lean_dec_ref(v_p_2648_);
goto v___jp_2656_;
}
else
{
lean_object* v___x_2672_; 
v___x_2672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2672_, 0, v_p_2648_);
return v___x_2672_;
}
}
v___jp_2656_:
{
lean_object* v_p_2657_; lean_object* v___x_2658_; lean_object* v_lctx_2659_; lean_object* v_nextIdx_2660_; lean_object* v___x_2662_; uint8_t v_isShared_2663_; uint8_t v_isSharedCheck_2670_; 
v_p_2657_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_p_2657_, 0, v_fvarId_2652_);
lean_ctor_set(v_p_2657_, 1, v_binderName_2653_);
lean_ctor_set(v_p_2657_, 2, v_type_2654_);
lean_ctor_set_uint8(v_p_2657_, sizeof(void*)*3, v_borrow_2649_);
v___x_2658_ = lean_st_ref_take(v_a_2650_);
v_lctx_2659_ = lean_ctor_get(v___x_2658_, 0);
v_nextIdx_2660_ = lean_ctor_get(v___x_2658_, 1);
v_isSharedCheck_2670_ = !lean_is_exclusive(v___x_2658_);
if (v_isSharedCheck_2670_ == 0)
{
v___x_2662_ = v___x_2658_;
v_isShared_2663_ = v_isSharedCheck_2670_;
goto v_resetjp_2661_;
}
else
{
lean_inc(v_nextIdx_2660_);
lean_inc(v_lctx_2659_);
lean_dec(v___x_2658_);
v___x_2662_ = lean_box(0);
v_isShared_2663_ = v_isSharedCheck_2670_;
goto v_resetjp_2661_;
}
v_resetjp_2661_:
{
lean_object* v___x_2664_; lean_object* v___x_2666_; 
lean_inc_ref(v_p_2657_);
v___x_2664_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_2647_, v_lctx_2659_, v_p_2657_);
if (v_isShared_2663_ == 0)
{
lean_ctor_set(v___x_2662_, 0, v___x_2664_);
v___x_2666_ = v___x_2662_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2669_; 
v_reuseFailAlloc_2669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2669_, 0, v___x_2664_);
lean_ctor_set(v_reuseFailAlloc_2669_, 1, v_nextIdx_2660_);
v___x_2666_ = v_reuseFailAlloc_2669_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
lean_object* v___x_2667_; lean_object* v___x_2668_; 
v___x_2667_ = lean_st_ref_put(v_a_2650_, v___x_2666_);
v___x_2668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2668_, 0, v_p_2657_);
return v___x_2668_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg___boxed(lean_object* v_pu_2673_, lean_object* v_p_2674_, lean_object* v_borrow_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_){
_start:
{
uint8_t v_pu_boxed_2678_; uint8_t v_borrow_boxed_2679_; lean_object* v_res_2680_; 
v_pu_boxed_2678_ = lean_unbox(v_pu_2673_);
v_borrow_boxed_2679_ = lean_unbox(v_borrow_2675_);
v_res_2680_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(v_pu_boxed_2678_, v_p_2674_, v_borrow_boxed_2679_, v_a_2676_);
lean_dec(v_a_2676_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp(uint8_t v_pu_2681_, lean_object* v_p_2682_, uint8_t v_borrow_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_, lean_object* v_a_2687_){
_start:
{
lean_object* v___x_2689_; 
v___x_2689_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(v_pu_2681_, v_p_2682_, v_borrow_2683_, v_a_2685_);
return v___x_2689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___boxed(lean_object* v_pu_2690_, lean_object* v_p_2691_, lean_object* v_borrow_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_){
_start:
{
uint8_t v_pu_boxed_2698_; uint8_t v_borrow_boxed_2699_; lean_object* v_res_2700_; 
v_pu_boxed_2698_ = lean_unbox(v_pu_2690_);
v_borrow_boxed_2699_ = lean_unbox(v_borrow_2692_);
v_res_2700_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp(v_pu_boxed_2698_, v_p_2691_, v_borrow_boxed_2699_, v_a_2693_, v_a_2694_, v_a_2695_, v_a_2696_);
lean_dec(v_a_2696_);
lean_dec_ref(v_a_2695_);
lean_dec(v_a_2694_);
lean_dec_ref(v_a_2693_);
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t v_pu_2701_, lean_object* v_decl_2702_, lean_object* v_type_2703_, lean_object* v_value_2704_, lean_object* v_a_2705_){
_start:
{
lean_object* v_fvarId_2707_; lean_object* v_binderName_2708_; lean_object* v_type_2709_; lean_object* v_value_2710_; size_t v___x_2726_; size_t v___x_2727_; uint8_t v___x_2728_; 
v_fvarId_2707_ = lean_ctor_get(v_decl_2702_, 0);
v_binderName_2708_ = lean_ctor_get(v_decl_2702_, 1);
v_type_2709_ = lean_ctor_get(v_decl_2702_, 2);
v_value_2710_ = lean_ctor_get(v_decl_2702_, 3);
v___x_2726_ = lean_ptr_addr(v_type_2703_);
v___x_2727_ = lean_ptr_addr(v_type_2709_);
v___x_2728_ = lean_usize_dec_eq(v___x_2726_, v___x_2727_);
if (v___x_2728_ == 0)
{
lean_inc(v_binderName_2708_);
lean_inc(v_fvarId_2707_);
lean_dec_ref(v_decl_2702_);
goto v___jp_2711_;
}
else
{
size_t v___x_2729_; size_t v___x_2730_; uint8_t v___x_2731_; 
v___x_2729_ = lean_ptr_addr(v_value_2704_);
v___x_2730_ = lean_ptr_addr(v_value_2710_);
v___x_2731_ = lean_usize_dec_eq(v___x_2729_, v___x_2730_);
if (v___x_2731_ == 0)
{
lean_inc(v_binderName_2708_);
lean_inc(v_fvarId_2707_);
lean_dec_ref(v_decl_2702_);
goto v___jp_2711_;
}
else
{
lean_object* v___x_2732_; 
lean_dec(v_value_2704_);
lean_dec_ref(v_type_2703_);
v___x_2732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2732_, 0, v_decl_2702_);
return v___x_2732_;
}
}
v___jp_2711_:
{
lean_object* v_decl_2712_; lean_object* v___x_2713_; lean_object* v_lctx_2714_; lean_object* v_nextIdx_2715_; lean_object* v___x_2717_; uint8_t v_isShared_2718_; uint8_t v_isSharedCheck_2725_; 
v_decl_2712_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_decl_2712_, 0, v_fvarId_2707_);
lean_ctor_set(v_decl_2712_, 1, v_binderName_2708_);
lean_ctor_set(v_decl_2712_, 2, v_type_2703_);
lean_ctor_set(v_decl_2712_, 3, v_value_2704_);
v___x_2713_ = lean_st_ref_take(v_a_2705_);
v_lctx_2714_ = lean_ctor_get(v___x_2713_, 0);
v_nextIdx_2715_ = lean_ctor_get(v___x_2713_, 1);
v_isSharedCheck_2725_ = !lean_is_exclusive(v___x_2713_);
if (v_isSharedCheck_2725_ == 0)
{
v___x_2717_ = v___x_2713_;
v_isShared_2718_ = v_isSharedCheck_2725_;
goto v_resetjp_2716_;
}
else
{
lean_inc(v_nextIdx_2715_);
lean_inc(v_lctx_2714_);
lean_dec(v___x_2713_);
v___x_2717_ = lean_box(0);
v_isShared_2718_ = v_isSharedCheck_2725_;
goto v_resetjp_2716_;
}
v_resetjp_2716_:
{
lean_object* v___x_2719_; lean_object* v___x_2721_; 
lean_inc_ref(v_decl_2712_);
v___x_2719_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v_pu_2701_, v_lctx_2714_, v_decl_2712_);
if (v_isShared_2718_ == 0)
{
lean_ctor_set(v___x_2717_, 0, v___x_2719_);
v___x_2721_ = v___x_2717_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___x_2719_);
lean_ctor_set(v_reuseFailAlloc_2724_, 1, v_nextIdx_2715_);
v___x_2721_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2722_ = lean_st_ref_put(v_a_2705_, v___x_2721_);
v___x_2723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2723_, 0, v_decl_2712_);
return v___x_2723_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg___boxed(lean_object* v_pu_2733_, lean_object* v_decl_2734_, lean_object* v_type_2735_, lean_object* v_value_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_){
_start:
{
uint8_t v_pu_boxed_2739_; lean_object* v_res_2740_; 
v_pu_boxed_2739_ = lean_unbox(v_pu_2733_);
v_res_2740_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_boxed_2739_, v_decl_2734_, v_type_2735_, v_value_2736_, v_a_2737_);
lean_dec(v_a_2737_);
return v_res_2740_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp(uint8_t v_pu_2741_, lean_object* v_decl_2742_, lean_object* v_type_2743_, lean_object* v_value_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_, lean_object* v_a_2748_){
_start:
{
lean_object* v___x_2750_; 
v___x_2750_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_2741_, v_decl_2742_, v_type_2743_, v_value_2744_, v_a_2746_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed(lean_object* v_pu_2751_, lean_object* v_decl_2752_, lean_object* v_type_2753_, lean_object* v_value_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_){
_start:
{
uint8_t v_pu_boxed_2760_; lean_object* v_res_2761_; 
v_pu_boxed_2760_ = lean_unbox(v_pu_2751_);
v_res_2761_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp(v_pu_boxed_2760_, v_decl_2752_, v_type_2753_, v_value_2754_, v_a_2755_, v_a_2756_, v_a_2757_, v_a_2758_);
lean_dec(v_a_2758_);
lean_dec_ref(v_a_2757_);
lean_dec(v_a_2756_);
lean_dec_ref(v_a_2755_);
return v_res_2761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t v_pu_2762_, lean_object* v_decl_2763_, lean_object* v_value_2764_, lean_object* v_a_2765_){
_start:
{
lean_object* v_type_2767_; lean_object* v___x_2768_; 
v_type_2767_ = lean_ctor_get(v_decl_2763_, 2);
lean_inc_ref(v_type_2767_);
v___x_2768_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_2762_, v_decl_2763_, v_type_2767_, v_value_2764_, v_a_2765_);
return v___x_2768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg___boxed(lean_object* v_pu_2769_, lean_object* v_decl_2770_, lean_object* v_value_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_){
_start:
{
uint8_t v_pu_boxed_2774_; lean_object* v_res_2775_; 
v_pu_boxed_2774_ = lean_unbox(v_pu_2769_);
v_res_2775_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v_pu_boxed_2774_, v_decl_2770_, v_value_2771_, v_a_2772_);
lean_dec(v_a_2772_);
return v_res_2775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue(uint8_t v_pu_2776_, lean_object* v_decl_2777_, lean_object* v_value_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_){
_start:
{
lean_object* v___x_2784_; 
v___x_2784_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v_pu_2776_, v_decl_2777_, v_value_2778_, v_a_2780_);
return v___x_2784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___boxed(lean_object* v_pu_2785_, lean_object* v_decl_2786_, lean_object* v_value_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_, lean_object* v_a_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_){
_start:
{
uint8_t v_pu_boxed_2793_; lean_object* v_res_2794_; 
v_pu_boxed_2793_ = lean_unbox(v_pu_2785_);
v_res_2794_ = l_Lean_Compiler_LCNF_LetDecl_updateValue(v_pu_boxed_2793_, v_decl_2786_, v_value_2787_, v_a_2788_, v_a_2789_, v_a_2790_, v_a_2791_);
lean_dec(v_a_2791_);
lean_dec_ref(v_a_2790_);
lean_dec(v_a_2789_);
lean_dec_ref(v_a_2788_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t v_pu_2795_, lean_object* v_decl_2796_, lean_object* v_type_2797_, lean_object* v_params_2798_, lean_object* v_value_2799_, lean_object* v_a_2800_){
_start:
{
lean_object* v_fvarId_2802_; lean_object* v_binderName_2803_; lean_object* v_params_2804_; lean_object* v_type_2805_; lean_object* v_value_2806_; size_t v___x_2822_; size_t v___x_2823_; uint8_t v___x_2824_; 
v_fvarId_2802_ = lean_ctor_get(v_decl_2796_, 0);
v_binderName_2803_ = lean_ctor_get(v_decl_2796_, 1);
v_params_2804_ = lean_ctor_get(v_decl_2796_, 2);
v_type_2805_ = lean_ctor_get(v_decl_2796_, 3);
v_value_2806_ = lean_ctor_get(v_decl_2796_, 4);
v___x_2822_ = lean_ptr_addr(v_type_2797_);
v___x_2823_ = lean_ptr_addr(v_type_2805_);
v___x_2824_ = lean_usize_dec_eq(v___x_2822_, v___x_2823_);
if (v___x_2824_ == 0)
{
lean_inc(v_binderName_2803_);
lean_inc(v_fvarId_2802_);
lean_dec_ref(v_decl_2796_);
goto v___jp_2807_;
}
else
{
size_t v___x_2825_; size_t v___x_2826_; uint8_t v___x_2827_; 
v___x_2825_ = lean_ptr_addr(v_params_2798_);
v___x_2826_ = lean_ptr_addr(v_params_2804_);
v___x_2827_ = lean_usize_dec_eq(v___x_2825_, v___x_2826_);
if (v___x_2827_ == 0)
{
lean_inc(v_binderName_2803_);
lean_inc(v_fvarId_2802_);
lean_dec_ref(v_decl_2796_);
goto v___jp_2807_;
}
else
{
size_t v___x_2828_; size_t v___x_2829_; uint8_t v___x_2830_; 
v___x_2828_ = lean_ptr_addr(v_value_2799_);
v___x_2829_ = lean_ptr_addr(v_value_2806_);
v___x_2830_ = lean_usize_dec_eq(v___x_2828_, v___x_2829_);
if (v___x_2830_ == 0)
{
lean_inc(v_binderName_2803_);
lean_inc(v_fvarId_2802_);
lean_dec_ref(v_decl_2796_);
goto v___jp_2807_;
}
else
{
lean_object* v___x_2831_; 
lean_dec_ref(v_value_2799_);
lean_dec_ref(v_params_2798_);
lean_dec_ref(v_type_2797_);
v___x_2831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2831_, 0, v_decl_2796_);
return v___x_2831_;
}
}
}
v___jp_2807_:
{
lean_object* v_decl_2808_; lean_object* v___x_2809_; lean_object* v_lctx_2810_; lean_object* v_nextIdx_2811_; lean_object* v___x_2813_; uint8_t v_isShared_2814_; uint8_t v_isSharedCheck_2821_; 
v_decl_2808_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_decl_2808_, 0, v_fvarId_2802_);
lean_ctor_set(v_decl_2808_, 1, v_binderName_2803_);
lean_ctor_set(v_decl_2808_, 2, v_params_2798_);
lean_ctor_set(v_decl_2808_, 3, v_type_2797_);
lean_ctor_set(v_decl_2808_, 4, v_value_2799_);
v___x_2809_ = lean_st_ref_take(v_a_2800_);
v_lctx_2810_ = lean_ctor_get(v___x_2809_, 0);
v_nextIdx_2811_ = lean_ctor_get(v___x_2809_, 1);
v_isSharedCheck_2821_ = !lean_is_exclusive(v___x_2809_);
if (v_isSharedCheck_2821_ == 0)
{
v___x_2813_ = v___x_2809_;
v_isShared_2814_ = v_isSharedCheck_2821_;
goto v_resetjp_2812_;
}
else
{
lean_inc(v_nextIdx_2811_);
lean_inc(v_lctx_2810_);
lean_dec(v___x_2809_);
v___x_2813_ = lean_box(0);
v_isShared_2814_ = v_isSharedCheck_2821_;
goto v_resetjp_2812_;
}
v_resetjp_2812_:
{
lean_object* v___x_2815_; lean_object* v___x_2817_; 
lean_inc_ref(v_decl_2808_);
v___x_2815_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v_pu_2795_, v_lctx_2810_, v_decl_2808_);
if (v_isShared_2814_ == 0)
{
lean_ctor_set(v___x_2813_, 0, v___x_2815_);
v___x_2817_ = v___x_2813_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2820_; 
v_reuseFailAlloc_2820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2820_, 0, v___x_2815_);
lean_ctor_set(v_reuseFailAlloc_2820_, 1, v_nextIdx_2811_);
v___x_2817_ = v_reuseFailAlloc_2820_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
lean_object* v___x_2818_; lean_object* v___x_2819_; 
v___x_2818_ = lean_st_ref_put(v_a_2800_, v___x_2817_);
v___x_2819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2819_, 0, v_decl_2808_);
return v___x_2819_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg___boxed(lean_object* v_pu_2832_, lean_object* v_decl_2833_, lean_object* v_type_2834_, lean_object* v_params_2835_, lean_object* v_value_2836_, lean_object* v_a_2837_, lean_object* v_a_2838_){
_start:
{
uint8_t v_pu_boxed_2839_; lean_object* v_res_2840_; 
v_pu_boxed_2839_ = lean_unbox(v_pu_2832_);
v_res_2840_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_boxed_2839_, v_decl_2833_, v_type_2834_, v_params_2835_, v_value_2836_, v_a_2837_);
lean_dec(v_a_2837_);
return v_res_2840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp(uint8_t v_pu_2841_, lean_object* v_decl_2842_, lean_object* v_type_2843_, lean_object* v_params_2844_, lean_object* v_value_2845_, lean_object* v_a_2846_, lean_object* v_a_2847_, lean_object* v_a_2848_, lean_object* v_a_2849_){
_start:
{
lean_object* v___x_2851_; 
v___x_2851_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2841_, v_decl_2842_, v_type_2843_, v_params_2844_, v_value_2845_, v_a_2847_);
return v___x_2851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed(lean_object* v_pu_2852_, lean_object* v_decl_2853_, lean_object* v_type_2854_, lean_object* v_params_2855_, lean_object* v_value_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_){
_start:
{
uint8_t v_pu_boxed_2862_; lean_object* v_res_2863_; 
v_pu_boxed_2862_ = lean_unbox(v_pu_2852_);
v_res_2863_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp(v_pu_boxed_2862_, v_decl_2853_, v_type_2854_, v_params_2855_, v_value_2856_, v_a_2857_, v_a_2858_, v_a_2859_, v_a_2860_);
lean_dec(v_a_2860_);
lean_dec_ref(v_a_2859_);
lean_dec(v_a_2858_);
lean_dec_ref(v_a_2857_);
return v_res_2863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg(uint8_t v_pu_2864_, lean_object* v_decl_2865_, lean_object* v_type_2866_, lean_object* v_value_2867_, lean_object* v_a_2868_){
_start:
{
lean_object* v_params_2870_; lean_object* v___x_2871_; 
v_params_2870_ = lean_ctor_get(v_decl_2865_, 2);
lean_inc_ref(v_params_2870_);
v___x_2871_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2864_, v_decl_2865_, v_type_2866_, v_params_2870_, v_value_2867_, v_a_2868_);
return v___x_2871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg___boxed(lean_object* v_pu_2872_, lean_object* v_decl_2873_, lean_object* v_type_2874_, lean_object* v_value_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_){
_start:
{
uint8_t v_pu_boxed_2878_; lean_object* v_res_2879_; 
v_pu_boxed_2878_ = lean_unbox(v_pu_2872_);
v_res_2879_ = l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg(v_pu_boxed_2878_, v_decl_2873_, v_type_2874_, v_value_2875_, v_a_2876_);
lean_dec(v_a_2876_);
return v_res_2879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27(uint8_t v_pu_2880_, lean_object* v_decl_2881_, lean_object* v_type_2882_, lean_object* v_value_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_, lean_object* v_a_2887_){
_start:
{
lean_object* v_params_2889_; lean_object* v___x_2890_; 
v_params_2889_ = lean_ctor_get(v_decl_2881_, 2);
lean_inc_ref(v_params_2889_);
v___x_2890_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2880_, v_decl_2881_, v_type_2882_, v_params_2889_, v_value_2883_, v_a_2885_);
return v___x_2890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___boxed(lean_object* v_pu_2891_, lean_object* v_decl_2892_, lean_object* v_type_2893_, lean_object* v_value_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_){
_start:
{
uint8_t v_pu_boxed_2900_; lean_object* v_res_2901_; 
v_pu_boxed_2900_ = lean_unbox(v_pu_2891_);
v_res_2901_ = l_Lean_Compiler_LCNF_FunDecl_update_x27(v_pu_boxed_2900_, v_decl_2892_, v_type_2893_, v_value_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_);
lean_dec(v_a_2898_);
lean_dec_ref(v_a_2897_);
lean_dec(v_a_2896_);
lean_dec_ref(v_a_2895_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg(uint8_t v_pu_2902_, lean_object* v_decl_2903_, lean_object* v_value_2904_, lean_object* v_a_2905_){
_start:
{
lean_object* v_params_2907_; lean_object* v_type_2908_; lean_object* v___x_2909_; 
v_params_2907_ = lean_ctor_get(v_decl_2903_, 2);
lean_inc_ref(v_params_2907_);
v_type_2908_ = lean_ctor_get(v_decl_2903_, 3);
lean_inc_ref(v_type_2908_);
v___x_2909_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2902_, v_decl_2903_, v_type_2908_, v_params_2907_, v_value_2904_, v_a_2905_);
return v___x_2909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg___boxed(lean_object* v_pu_2910_, lean_object* v_decl_2911_, lean_object* v_value_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_){
_start:
{
uint8_t v_pu_boxed_2915_; lean_object* v_res_2916_; 
v_pu_boxed_2915_ = lean_unbox(v_pu_2910_);
v_res_2916_ = l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg(v_pu_boxed_2915_, v_decl_2911_, v_value_2912_, v_a_2913_);
lean_dec(v_a_2913_);
return v_res_2916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue(uint8_t v_pu_2917_, lean_object* v_decl_2918_, lean_object* v_value_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_){
_start:
{
lean_object* v_params_2925_; lean_object* v_type_2926_; lean_object* v___x_2927_; 
v_params_2925_ = lean_ctor_get(v_decl_2918_, 2);
lean_inc_ref(v_params_2925_);
v_type_2926_ = lean_ctor_get(v_decl_2918_, 3);
lean_inc_ref(v_type_2926_);
v___x_2927_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2917_, v_decl_2918_, v_type_2926_, v_params_2925_, v_value_2919_, v_a_2921_);
return v___x_2927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___boxed(lean_object* v_pu_2928_, lean_object* v_decl_2929_, lean_object* v_value_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_, lean_object* v_a_2933_, lean_object* v_a_2934_, lean_object* v_a_2935_){
_start:
{
uint8_t v_pu_boxed_2936_; lean_object* v_res_2937_; 
v_pu_boxed_2936_ = lean_unbox(v_pu_2928_);
v_res_2937_ = l_Lean_Compiler_LCNF_FunDecl_updateValue(v_pu_boxed_2936_, v_decl_2929_, v_value_2930_, v_a_2931_, v_a_2932_, v_a_2933_, v_a_2934_);
lean_dec(v_a_2934_);
lean_dec_ref(v_a_2933_);
lean_dec(v_a_2932_);
lean_dec_ref(v_a_2931_);
return v_res_2937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__0(uint8_t v_pu_2938_, lean_object* v_p_2939_, lean_object* v_inst_2940_, lean_object* v_____do__lift_2941_){
_start:
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; 
v___x_2942_ = lean_box(v_pu_2938_);
v___x_2943_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed), 8, 3);
lean_closure_set(v___x_2943_, 0, v___x_2942_);
lean_closure_set(v___x_2943_, 1, v_p_2939_);
lean_closure_set(v___x_2943_, 2, v_____do__lift_2941_);
v___x_2944_ = lean_apply_2(v_inst_2940_, lean_box(0), v___x_2943_);
return v___x_2944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed(lean_object* v_pu_2945_, lean_object* v_p_2946_, lean_object* v_inst_2947_, lean_object* v_____do__lift_2948_){
_start:
{
uint8_t v_pu_boxed_2949_; lean_object* v_res_2950_; 
v_pu_boxed_2949_ = lean_unbox(v_pu_2945_);
v_res_2950_ = l_Lean_Compiler_LCNF_normParam___redArg___lam__0(v_pu_boxed_2949_, v_p_2946_, v_inst_2947_, v_____do__lift_2948_);
return v_res_2950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__1(uint8_t v_pu_2951_, uint8_t v_t_2952_, lean_object* v_type_2953_, lean_object* v_toPure_2954_, lean_object* v_____do__lift_2955_){
_start:
{
lean_object* v___x_2956_; lean_object* v___x_2957_; 
v___x_2956_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_2951_, v_____do__lift_2955_, v_t_2952_, v_type_2953_);
v___x_2957_ = lean_apply_2(v_toPure_2954_, lean_box(0), v___x_2956_);
return v___x_2957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed(lean_object* v_pu_2958_, lean_object* v_t_2959_, lean_object* v_type_2960_, lean_object* v_toPure_2961_, lean_object* v_____do__lift_2962_){
_start:
{
uint8_t v_pu_boxed_2963_; uint8_t v_t_boxed_2964_; lean_object* v_res_2965_; 
v_pu_boxed_2963_ = lean_unbox(v_pu_2958_);
v_t_boxed_2964_ = lean_unbox(v_t_2959_);
v_res_2965_ = l_Lean_Compiler_LCNF_normParam___redArg___lam__1(v_pu_boxed_2963_, v_t_boxed_2964_, v_type_2960_, v_toPure_2961_, v_____do__lift_2962_);
lean_dec_ref(v_____do__lift_2962_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg(uint8_t v_pu_2966_, uint8_t v_t_2967_, lean_object* v_inst_2968_, lean_object* v_inst_2969_, lean_object* v_inst_2970_, lean_object* v_p_2971_){
_start:
{
lean_object* v_toApplicative_2972_; lean_object* v_toBind_2973_; lean_object* v_type_2974_; lean_object* v_toPure_2975_; lean_object* v___x_2976_; lean_object* v___f_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___f_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; 
v_toApplicative_2972_ = lean_ctor_get(v_inst_2969_, 0);
lean_inc_ref(v_toApplicative_2972_);
v_toBind_2973_ = lean_ctor_get(v_inst_2969_, 1);
lean_inc_n(v_toBind_2973_, 2);
lean_dec_ref(v_inst_2969_);
v_type_2974_ = lean_ctor_get(v_p_2971_, 2);
lean_inc_ref(v_type_2974_);
v_toPure_2975_ = lean_ctor_get(v_toApplicative_2972_, 1);
lean_inc(v_toPure_2975_);
lean_dec_ref(v_toApplicative_2972_);
v___x_2976_ = lean_box(v_pu_2966_);
v___f_2977_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2977_, 0, v___x_2976_);
lean_closure_set(v___f_2977_, 1, v_p_2971_);
lean_closure_set(v___f_2977_, 2, v_inst_2968_);
v___x_2978_ = lean_box(v_pu_2966_);
v___x_2979_ = lean_box(v_t_2967_);
v___f_2980_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2980_, 0, v___x_2978_);
lean_closure_set(v___f_2980_, 1, v___x_2979_);
lean_closure_set(v___f_2980_, 2, v_type_2974_);
lean_closure_set(v___f_2980_, 3, v_toPure_2975_);
v___x_2981_ = lean_apply_4(v_toBind_2973_, lean_box(0), lean_box(0), v_inst_2970_, v___f_2980_);
v___x_2982_ = lean_apply_4(v_toBind_2973_, lean_box(0), lean_box(0), v___x_2981_, v___f_2977_);
return v___x_2982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___boxed(lean_object* v_pu_2983_, lean_object* v_t_2984_, lean_object* v_inst_2985_, lean_object* v_inst_2986_, lean_object* v_inst_2987_, lean_object* v_p_2988_){
_start:
{
uint8_t v_pu_boxed_2989_; uint8_t v_t_boxed_2990_; lean_object* v_res_2991_; 
v_pu_boxed_2989_ = lean_unbox(v_pu_2983_);
v_t_boxed_2990_ = lean_unbox(v_t_2984_);
v_res_2991_ = l_Lean_Compiler_LCNF_normParam___redArg(v_pu_boxed_2989_, v_t_boxed_2990_, v_inst_2985_, v_inst_2986_, v_inst_2987_, v_p_2988_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam(lean_object* v_m_2992_, uint8_t v_pu_2993_, uint8_t v_t_2994_, lean_object* v_inst_2995_, lean_object* v_inst_2996_, lean_object* v_inst_2997_, lean_object* v_p_2998_){
_start:
{
lean_object* v_toApplicative_2999_; lean_object* v_toBind_3000_; lean_object* v_type_3001_; lean_object* v_toPure_3002_; lean_object* v___x_3003_; lean_object* v___f_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___f_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; 
v_toApplicative_2999_ = lean_ctor_get(v_inst_2996_, 0);
lean_inc_ref(v_toApplicative_2999_);
v_toBind_3000_ = lean_ctor_get(v_inst_2996_, 1);
lean_inc_n(v_toBind_3000_, 2);
lean_dec_ref(v_inst_2996_);
v_type_3001_ = lean_ctor_get(v_p_2998_, 2);
lean_inc_ref(v_type_3001_);
v_toPure_3002_ = lean_ctor_get(v_toApplicative_2999_, 1);
lean_inc(v_toPure_3002_);
lean_dec_ref(v_toApplicative_2999_);
v___x_3003_ = lean_box(v_pu_2993_);
v___f_3004_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3004_, 0, v___x_3003_);
lean_closure_set(v___f_3004_, 1, v_p_2998_);
lean_closure_set(v___f_3004_, 2, v_inst_2995_);
v___x_3005_ = lean_box(v_pu_2993_);
v___x_3006_ = lean_box(v_t_2994_);
v___f_3007_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_3007_, 0, v___x_3005_);
lean_closure_set(v___f_3007_, 1, v___x_3006_);
lean_closure_set(v___f_3007_, 2, v_type_3001_);
lean_closure_set(v___f_3007_, 3, v_toPure_3002_);
v___x_3008_ = lean_apply_4(v_toBind_3000_, lean_box(0), lean_box(0), v_inst_2997_, v___f_3007_);
v___x_3009_ = lean_apply_4(v_toBind_3000_, lean_box(0), lean_box(0), v___x_3008_, v___f_3004_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___boxed(lean_object* v_m_3010_, lean_object* v_pu_3011_, lean_object* v_t_3012_, lean_object* v_inst_3013_, lean_object* v_inst_3014_, lean_object* v_inst_3015_, lean_object* v_p_3016_){
_start:
{
uint8_t v_pu_boxed_3017_; uint8_t v_t_boxed_3018_; lean_object* v_res_3019_; 
v_pu_boxed_3017_ = lean_unbox(v_pu_3011_);
v_t_boxed_3018_ = lean_unbox(v_t_3012_);
v_res_3019_ = l_Lean_Compiler_LCNF_normParam(v_m_3010_, v_pu_boxed_3017_, v_t_boxed_3018_, v_inst_3013_, v_inst_3014_, v_inst_3015_, v_p_3016_);
return v_res_3019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___redArg(uint8_t v_pu_3020_, uint8_t v_t_3021_, lean_object* v_inst_3022_, lean_object* v_inst_3023_, lean_object* v_inst_3024_, lean_object* v_ps_3025_){
_start:
{
lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; 
v___x_3026_ = lean_box(v_pu_3020_);
v___x_3027_ = lean_box(v_t_3021_);
lean_inc_ref(v_inst_3023_);
v___x_3028_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___boxed), 7, 6);
lean_closure_set(v___x_3028_, 0, lean_box(0));
lean_closure_set(v___x_3028_, 1, v___x_3026_);
lean_closure_set(v___x_3028_, 2, v___x_3027_);
lean_closure_set(v___x_3028_, 3, v_inst_3022_);
lean_closure_set(v___x_3028_, 4, v_inst_3023_);
lean_closure_set(v___x_3028_, 5, v_inst_3024_);
v___x_3029_ = lean_unsigned_to_nat(0u);
v___x_3030_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go(lean_box(0), lean_box(0), v_inst_3023_, v___x_3028_, v___x_3029_, v_ps_3025_);
return v___x_3030_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___redArg___boxed(lean_object* v_pu_3031_, lean_object* v_t_3032_, lean_object* v_inst_3033_, lean_object* v_inst_3034_, lean_object* v_inst_3035_, lean_object* v_ps_3036_){
_start:
{
uint8_t v_pu_boxed_3037_; uint8_t v_t_boxed_3038_; lean_object* v_res_3039_; 
v_pu_boxed_3037_ = lean_unbox(v_pu_3031_);
v_t_boxed_3038_ = lean_unbox(v_t_3032_);
v_res_3039_ = l_Lean_Compiler_LCNF_normParams___redArg(v_pu_boxed_3037_, v_t_boxed_3038_, v_inst_3033_, v_inst_3034_, v_inst_3035_, v_ps_3036_);
return v_res_3039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams(lean_object* v_m_3040_, uint8_t v_pu_3041_, uint8_t v_t_3042_, lean_object* v_inst_3043_, lean_object* v_inst_3044_, lean_object* v_inst_3045_, lean_object* v_ps_3046_){
_start:
{
lean_object* v___x_3047_; 
v___x_3047_ = l_Lean_Compiler_LCNF_normParams___redArg(v_pu_3041_, v_t_3042_, v_inst_3043_, v_inst_3044_, v_inst_3045_, v_ps_3046_);
return v___x_3047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___boxed(lean_object* v_m_3048_, lean_object* v_pu_3049_, lean_object* v_t_3050_, lean_object* v_inst_3051_, lean_object* v_inst_3052_, lean_object* v_inst_3053_, lean_object* v_ps_3054_){
_start:
{
uint8_t v_pu_boxed_3055_; uint8_t v_t_boxed_3056_; lean_object* v_res_3057_; 
v_pu_boxed_3055_ = lean_unbox(v_pu_3049_);
v_t_boxed_3056_ = lean_unbox(v_t_3050_);
v_res_3057_ = l_Lean_Compiler_LCNF_normParams(v_m_3048_, v_pu_boxed_3055_, v_t_boxed_3056_, v_inst_3051_, v_inst_3052_, v_inst_3053_, v_ps_3054_);
return v_res_3057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0(uint8_t v_pu_3058_, lean_object* v_decl_3059_, lean_object* v_____do__lift_3060_, lean_object* v_inst_3061_, lean_object* v_____do__lift_3062_){
_start:
{
lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; 
v___x_3063_ = lean_box(v_pu_3058_);
v___x_3064_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed), 9, 4);
lean_closure_set(v___x_3064_, 0, v___x_3063_);
lean_closure_set(v___x_3064_, 1, v_decl_3059_);
lean_closure_set(v___x_3064_, 2, v_____do__lift_3060_);
lean_closure_set(v___x_3064_, 3, v_____do__lift_3062_);
v___x_3065_ = lean_apply_2(v_inst_3061_, lean_box(0), v___x_3064_);
return v___x_3065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0___boxed(lean_object* v_pu_3066_, lean_object* v_decl_3067_, lean_object* v_____do__lift_3068_, lean_object* v_inst_3069_, lean_object* v_____do__lift_3070_){
_start:
{
uint8_t v_pu_boxed_3071_; lean_object* v_res_3072_; 
v_pu_boxed_3071_ = lean_unbox(v_pu_3066_);
v_res_3072_ = l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0(v_pu_boxed_3071_, v_decl_3067_, v_____do__lift_3068_, v_inst_3069_, v_____do__lift_3070_);
return v_res_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1(uint8_t v_pu_3073_, lean_object* v_value_3074_, uint8_t v_t_3075_, lean_object* v_toPure_3076_, lean_object* v_____do__lift_3077_){
_start:
{
lean_object* v___x_3078_; lean_object* v___x_3079_; 
v___x_3078_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_3073_, v_____do__lift_3077_, v_value_3074_, v_t_3075_);
v___x_3079_ = lean_apply_2(v_toPure_3076_, lean_box(0), v___x_3078_);
return v___x_3079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1___boxed(lean_object* v_pu_3080_, lean_object* v_value_3081_, lean_object* v_t_3082_, lean_object* v_toPure_3083_, lean_object* v_____do__lift_3084_){
_start:
{
uint8_t v_pu_boxed_3085_; uint8_t v_t_boxed_3086_; lean_object* v_res_3087_; 
v_pu_boxed_3085_ = lean_unbox(v_pu_3080_);
v_t_boxed_3086_ = lean_unbox(v_t_3082_);
v_res_3087_ = l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1(v_pu_boxed_3085_, v_value_3081_, v_t_boxed_3086_, v_toPure_3083_, v_____do__lift_3084_);
lean_dec_ref(v_____do__lift_3084_);
return v_res_3087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2(uint8_t v_pu_3088_, lean_object* v_decl_3089_, lean_object* v_inst_3090_, lean_object* v_value_3091_, uint8_t v_t_3092_, lean_object* v_toPure_3093_, lean_object* v_toBind_3094_, lean_object* v_inst_3095_, lean_object* v_____do__lift_3096_){
_start:
{
lean_object* v___x_3097_; lean_object* v___f_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___f_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; 
v___x_3097_ = lean_box(v_pu_3088_);
v___f_3098_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3098_, 0, v___x_3097_);
lean_closure_set(v___f_3098_, 1, v_decl_3089_);
lean_closure_set(v___f_3098_, 2, v_____do__lift_3096_);
lean_closure_set(v___f_3098_, 3, v_inst_3090_);
v___x_3099_ = lean_box(v_pu_3088_);
v___x_3100_ = lean_box(v_t_3092_);
v___f_3101_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_3101_, 0, v___x_3099_);
lean_closure_set(v___f_3101_, 1, v_value_3091_);
lean_closure_set(v___f_3101_, 2, v___x_3100_);
lean_closure_set(v___f_3101_, 3, v_toPure_3093_);
lean_inc(v_toBind_3094_);
v___x_3102_ = lean_apply_4(v_toBind_3094_, lean_box(0), lean_box(0), v_inst_3095_, v___f_3101_);
v___x_3103_ = lean_apply_4(v_toBind_3094_, lean_box(0), lean_box(0), v___x_3102_, v___f_3098_);
return v___x_3103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2___boxed(lean_object* v_pu_3104_, lean_object* v_decl_3105_, lean_object* v_inst_3106_, lean_object* v_value_3107_, lean_object* v_t_3108_, lean_object* v_toPure_3109_, lean_object* v_toBind_3110_, lean_object* v_inst_3111_, lean_object* v_____do__lift_3112_){
_start:
{
uint8_t v_pu_boxed_3113_; uint8_t v_t_boxed_3114_; lean_object* v_res_3115_; 
v_pu_boxed_3113_ = lean_unbox(v_pu_3104_);
v_t_boxed_3114_ = lean_unbox(v_t_3108_);
v_res_3115_ = l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2(v_pu_boxed_3113_, v_decl_3105_, v_inst_3106_, v_value_3107_, v_t_boxed_3114_, v_toPure_3109_, v_toBind_3110_, v_inst_3111_, v_____do__lift_3112_);
return v_res_3115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg(uint8_t v_pu_3116_, uint8_t v_t_3117_, lean_object* v_inst_3118_, lean_object* v_inst_3119_, lean_object* v_inst_3120_, lean_object* v_decl_3121_){
_start:
{
lean_object* v_toApplicative_3122_; lean_object* v_toBind_3123_; lean_object* v_type_3124_; lean_object* v_value_3125_; lean_object* v_toPure_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___f_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___f_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; 
v_toApplicative_3122_ = lean_ctor_get(v_inst_3119_, 0);
lean_inc_ref(v_toApplicative_3122_);
v_toBind_3123_ = lean_ctor_get(v_inst_3119_, 1);
lean_inc_n(v_toBind_3123_, 3);
lean_dec_ref(v_inst_3119_);
v_type_3124_ = lean_ctor_get(v_decl_3121_, 2);
lean_inc_ref(v_type_3124_);
v_value_3125_ = lean_ctor_get(v_decl_3121_, 3);
lean_inc(v_value_3125_);
v_toPure_3126_ = lean_ctor_get(v_toApplicative_3122_, 1);
lean_inc_n(v_toPure_3126_, 2);
lean_dec_ref(v_toApplicative_3122_);
v___x_3127_ = lean_box(v_pu_3116_);
v___x_3128_ = lean_box(v_t_3117_);
lean_inc(v_inst_3120_);
v___f_3129_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_3129_, 0, v___x_3127_);
lean_closure_set(v___f_3129_, 1, v_decl_3121_);
lean_closure_set(v___f_3129_, 2, v_inst_3118_);
lean_closure_set(v___f_3129_, 3, v_value_3125_);
lean_closure_set(v___f_3129_, 4, v___x_3128_);
lean_closure_set(v___f_3129_, 5, v_toPure_3126_);
lean_closure_set(v___f_3129_, 6, v_toBind_3123_);
lean_closure_set(v___f_3129_, 7, v_inst_3120_);
v___x_3130_ = lean_box(v_pu_3116_);
v___x_3131_ = lean_box(v_t_3117_);
v___f_3132_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_3132_, 0, v___x_3130_);
lean_closure_set(v___f_3132_, 1, v___x_3131_);
lean_closure_set(v___f_3132_, 2, v_type_3124_);
lean_closure_set(v___f_3132_, 3, v_toPure_3126_);
v___x_3133_ = lean_apply_4(v_toBind_3123_, lean_box(0), lean_box(0), v_inst_3120_, v___f_3132_);
v___x_3134_ = lean_apply_4(v_toBind_3123_, lean_box(0), lean_box(0), v___x_3133_, v___f_3129_);
return v___x_3134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___boxed(lean_object* v_pu_3135_, lean_object* v_t_3136_, lean_object* v_inst_3137_, lean_object* v_inst_3138_, lean_object* v_inst_3139_, lean_object* v_decl_3140_){
_start:
{
uint8_t v_pu_boxed_3141_; uint8_t v_t_boxed_3142_; lean_object* v_res_3143_; 
v_pu_boxed_3141_ = lean_unbox(v_pu_3135_);
v_t_boxed_3142_ = lean_unbox(v_t_3136_);
v_res_3143_ = l_Lean_Compiler_LCNF_normLetDecl___redArg(v_pu_boxed_3141_, v_t_boxed_3142_, v_inst_3137_, v_inst_3138_, v_inst_3139_, v_decl_3140_);
return v_res_3143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl(lean_object* v_m_3144_, uint8_t v_pu_3145_, uint8_t v_t_3146_, lean_object* v_inst_3147_, lean_object* v_inst_3148_, lean_object* v_inst_3149_, lean_object* v_decl_3150_){
_start:
{
lean_object* v___x_3151_; 
v___x_3151_ = l_Lean_Compiler_LCNF_normLetDecl___redArg(v_pu_3145_, v_t_3146_, v_inst_3147_, v_inst_3148_, v_inst_3149_, v_decl_3150_);
return v___x_3151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___boxed(lean_object* v_m_3152_, lean_object* v_pu_3153_, lean_object* v_t_3154_, lean_object* v_inst_3155_, lean_object* v_inst_3156_, lean_object* v_inst_3157_, lean_object* v_decl_3158_){
_start:
{
uint8_t v_pu_boxed_3159_; uint8_t v_t_boxed_3160_; lean_object* v_res_3161_; 
v_pu_boxed_3159_ = lean_unbox(v_pu_3153_);
v_t_boxed_3160_ = lean_unbox(v_t_3154_);
v_res_3161_ = l_Lean_Compiler_LCNF_normLetDecl(v_m_3152_, v_pu_boxed_3159_, v_t_boxed_3160_, v_inst_3155_, v_inst_3156_, v_inst_3157_, v_decl_3158_);
return v_res_3161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg(){
_start:
{
lean_object* v___x_3163_; lean_object* v_toApplicative_3164_; lean_object* v_toFunctor_3165_; lean_object* v_toSeq_3166_; lean_object* v_toSeqLeft_3167_; lean_object* v_toSeqRight_3168_; lean_object* v___f_3169_; lean_object* v___f_3170_; lean_object* v___f_3171_; lean_object* v___f_3172_; lean_object* v___x_3173_; lean_object* v___f_3174_; lean_object* v___f_3175_; lean_object* v___f_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v_toApplicative_3180_; lean_object* v___x_3182_; uint8_t v_isShared_3183_; uint8_t v_isSharedCheck_3208_; 
v___x_3163_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1, &l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1_once, _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1);
v_toApplicative_3164_ = lean_ctor_get(v___x_3163_, 0);
v_toFunctor_3165_ = lean_ctor_get(v_toApplicative_3164_, 0);
v_toSeq_3166_ = lean_ctor_get(v_toApplicative_3164_, 2);
v_toSeqLeft_3167_ = lean_ctor_get(v_toApplicative_3164_, 3);
v_toSeqRight_3168_ = lean_ctor_get(v_toApplicative_3164_, 4);
v___f_3169_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__2));
v___f_3170_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__3));
lean_inc_ref_n(v_toFunctor_3165_, 2);
v___f_3171_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3171_, 0, v_toFunctor_3165_);
v___f_3172_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3172_, 0, v_toFunctor_3165_);
v___x_3173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3173_, 0, v___f_3171_);
lean_ctor_set(v___x_3173_, 1, v___f_3172_);
lean_inc(v_toSeqRight_3168_);
v___f_3174_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3174_, 0, v_toSeqRight_3168_);
lean_inc(v_toSeqLeft_3167_);
v___f_3175_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3175_, 0, v_toSeqLeft_3167_);
lean_inc(v_toSeq_3166_);
v___f_3176_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3176_, 0, v_toSeq_3166_);
v___x_3177_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3177_, 0, v___x_3173_);
lean_ctor_set(v___x_3177_, 1, v___f_3169_);
lean_ctor_set(v___x_3177_, 2, v___f_3176_);
lean_ctor_set(v___x_3177_, 3, v___f_3175_);
lean_ctor_set(v___x_3177_, 4, v___f_3174_);
v___x_3178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3178_, 0, v___x_3177_);
lean_ctor_set(v___x_3178_, 1, v___f_3170_);
v___x_3179_ = l_StateRefT_x27_instMonad___redArg(v___x_3178_);
v_toApplicative_3180_ = lean_ctor_get(v___x_3179_, 0);
v_isSharedCheck_3208_ = !lean_is_exclusive(v___x_3179_);
if (v_isSharedCheck_3208_ == 0)
{
lean_object* v_unused_3209_; 
v_unused_3209_ = lean_ctor_get(v___x_3179_, 1);
lean_dec(v_unused_3209_);
v___x_3182_ = v___x_3179_;
v_isShared_3183_ = v_isSharedCheck_3208_;
goto v_resetjp_3181_;
}
else
{
lean_inc(v_toApplicative_3180_);
lean_dec(v___x_3179_);
v___x_3182_ = lean_box(0);
v_isShared_3183_ = v_isSharedCheck_3208_;
goto v_resetjp_3181_;
}
v_resetjp_3181_:
{
lean_object* v_toFunctor_3184_; lean_object* v_toSeq_3185_; lean_object* v_toSeqLeft_3186_; lean_object* v_toSeqRight_3187_; lean_object* v___x_3189_; uint8_t v_isShared_3190_; uint8_t v_isSharedCheck_3206_; 
v_toFunctor_3184_ = lean_ctor_get(v_toApplicative_3180_, 0);
v_toSeq_3185_ = lean_ctor_get(v_toApplicative_3180_, 2);
v_toSeqLeft_3186_ = lean_ctor_get(v_toApplicative_3180_, 3);
v_toSeqRight_3187_ = lean_ctor_get(v_toApplicative_3180_, 4);
v_isSharedCheck_3206_ = !lean_is_exclusive(v_toApplicative_3180_);
if (v_isSharedCheck_3206_ == 0)
{
lean_object* v_unused_3207_; 
v_unused_3207_ = lean_ctor_get(v_toApplicative_3180_, 1);
lean_dec(v_unused_3207_);
v___x_3189_ = v_toApplicative_3180_;
v_isShared_3190_ = v_isSharedCheck_3206_;
goto v_resetjp_3188_;
}
else
{
lean_inc(v_toSeqRight_3187_);
lean_inc(v_toSeqLeft_3186_);
lean_inc(v_toSeq_3185_);
lean_inc(v_toFunctor_3184_);
lean_dec(v_toApplicative_3180_);
v___x_3189_ = lean_box(0);
v_isShared_3190_ = v_isSharedCheck_3206_;
goto v_resetjp_3188_;
}
v_resetjp_3188_:
{
lean_object* v___f_3191_; lean_object* v___f_3192_; lean_object* v___f_3193_; lean_object* v___f_3194_; lean_object* v___x_3195_; lean_object* v___f_3196_; lean_object* v___f_3197_; lean_object* v___f_3198_; lean_object* v___x_3200_; 
v___f_3191_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__4));
v___f_3192_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__5));
lean_inc_ref(v_toFunctor_3184_);
v___f_3193_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3193_, 0, v_toFunctor_3184_);
v___f_3194_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3194_, 0, v_toFunctor_3184_);
v___x_3195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3195_, 0, v___f_3193_);
lean_ctor_set(v___x_3195_, 1, v___f_3194_);
v___f_3196_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3196_, 0, v_toSeqRight_3187_);
v___f_3197_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3197_, 0, v_toSeqLeft_3186_);
v___f_3198_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3198_, 0, v_toSeq_3185_);
if (v_isShared_3190_ == 0)
{
lean_ctor_set(v___x_3189_, 4, v___f_3196_);
lean_ctor_set(v___x_3189_, 3, v___f_3197_);
lean_ctor_set(v___x_3189_, 2, v___f_3198_);
lean_ctor_set(v___x_3189_, 1, v___f_3191_);
lean_ctor_set(v___x_3189_, 0, v___x_3195_);
v___x_3200_ = v___x_3189_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3205_; 
v_reuseFailAlloc_3205_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3205_, 0, v___x_3195_);
lean_ctor_set(v_reuseFailAlloc_3205_, 1, v___f_3191_);
lean_ctor_set(v_reuseFailAlloc_3205_, 2, v___f_3198_);
lean_ctor_set(v_reuseFailAlloc_3205_, 3, v___f_3197_);
lean_ctor_set(v_reuseFailAlloc_3205_, 4, v___f_3196_);
v___x_3200_ = v_reuseFailAlloc_3205_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
lean_object* v___x_3202_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 1, v___f_3192_);
lean_ctor_set(v___x_3182_, 0, v___x_3200_);
v___x_3202_ = v___x_3182_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v___x_3200_);
lean_ctor_set(v_reuseFailAlloc_3204_, 1, v___f_3192_);
v___x_3202_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
lean_object* v___x_3203_; 
v___x_3203_ = lean_alloc_closure((void*)(l_ReaderT_read___boxed), 4, 3);
lean_closure_set(v___x_3203_, 0, lean_box(0));
lean_closure_set(v___x_3203_, 1, lean_box(0));
lean_closure_set(v___x_3203_, 2, v___x_3202_);
return v___x_3203_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg___boxed(lean_object* v___dummy_3210_){
_start:
{
lean_object* v_res_3211_; 
v_res_3211_ = l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg();
return v_res_3211_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0(void){
_start:
{
lean_object* v___x_3212_; 
v___x_3212_ = l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg();
return v___x_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM(uint8_t v_pu_3213_, uint8_t v_t_3214_){
_start:
{
lean_object* v___x_3215_; 
v___x_3215_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0, &l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0_once, _init_l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0);
return v___x_3215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___boxed(lean_object* v_pu_3216_, lean_object* v_t_3217_){
_start:
{
uint8_t v_pu_boxed_3218_; uint8_t v_t_boxed_3219_; lean_object* v_res_3220_; 
v_pu_boxed_3218_ = lean_unbox(v_pu_3216_);
v_t_boxed_3219_ = lean_unbox(v_t_3217_);
v_res_3220_ = l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM(v_pu_boxed_3218_, v_t_boxed_3219_);
return v_res_3220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___redArg(uint8_t v_pu_3221_, lean_object* v_inst_3222_, lean_object* v_result_3223_, lean_object* v_x_3224_){
_start:
{
if (lean_obj_tag(v_result_3223_) == 0)
{
lean_object* v_fvarId_3225_; lean_object* v___x_3226_; 
lean_dec(v_inst_3222_);
v_fvarId_3225_ = lean_ctor_get(v_result_3223_, 0);
lean_inc(v_fvarId_3225_);
lean_dec_ref_known(v_result_3223_, 1);
v___x_3226_ = lean_apply_1(v_x_3224_, v_fvarId_3225_);
return v___x_3226_;
}
else
{
lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; 
lean_dec(v_x_3224_);
v___x_3227_ = lean_box(v_pu_3221_);
v___x_3228_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_mkReturnErased___boxed), 6, 1);
lean_closure_set(v___x_3228_, 0, v___x_3227_);
v___x_3229_ = lean_apply_2(v_inst_3222_, lean_box(0), v___x_3228_);
return v___x_3229_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___redArg___boxed(lean_object* v_pu_3230_, lean_object* v_inst_3231_, lean_object* v_result_3232_, lean_object* v_x_3233_){
_start:
{
uint8_t v_pu_boxed_3234_; lean_object* v_res_3235_; 
v_pu_boxed_3234_ = lean_unbox(v_pu_3230_);
v_res_3235_ = l_Lean_Compiler_LCNF_withNormFVarResult___redArg(v_pu_boxed_3234_, v_inst_3231_, v_result_3232_, v_x_3233_);
return v_res_3235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult(lean_object* v_m_3236_, uint8_t v_pu_3237_, lean_object* v_inst_3238_, lean_object* v_inst_3239_, lean_object* v_result_3240_, lean_object* v_x_3241_){
_start:
{
if (lean_obj_tag(v_result_3240_) == 0)
{
lean_object* v_fvarId_3242_; lean_object* v___x_3243_; 
lean_dec(v_inst_3238_);
v_fvarId_3242_ = lean_ctor_get(v_result_3240_, 0);
lean_inc(v_fvarId_3242_);
lean_dec_ref_known(v_result_3240_, 1);
v___x_3243_ = lean_apply_1(v_x_3241_, v_fvarId_3242_);
return v___x_3243_;
}
else
{
lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; 
lean_dec(v_x_3241_);
v___x_3244_ = lean_box(v_pu_3237_);
v___x_3245_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_mkReturnErased___boxed), 6, 1);
lean_closure_set(v___x_3245_, 0, v___x_3244_);
v___x_3246_ = lean_apply_2(v_inst_3238_, lean_box(0), v___x_3245_);
return v___x_3246_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___boxed(lean_object* v_m_3247_, lean_object* v_pu_3248_, lean_object* v_inst_3249_, lean_object* v_inst_3250_, lean_object* v_result_3251_, lean_object* v_x_3252_){
_start:
{
uint8_t v_pu_boxed_3253_; lean_object* v_res_3254_; 
v_pu_boxed_3253_ = lean_unbox(v_pu_3248_);
v_res_3254_ = l_Lean_Compiler_LCNF_withNormFVarResult(v_m_3247_, v_pu_boxed_3253_, v_inst_3249_, v_inst_3250_, v_result_3251_, v_x_3252_);
lean_dec_ref(v_inst_3250_);
return v_res_3254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(uint8_t v_pu_3255_, uint8_t v_t_3256_, lean_object* v_args_3257_, lean_object* v___y_3258_){
_start:
{
lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3260_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_3255_, v___y_3258_, v_args_3257_, v_t_3256_);
v___x_3261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3261_, 0, v___x_3260_);
return v___x_3261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg___boxed(lean_object* v_pu_3262_, lean_object* v_t_3263_, lean_object* v_args_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_){
_start:
{
uint8_t v_pu_boxed_3267_; uint8_t v_t_boxed_3268_; lean_object* v_res_3269_; 
v_pu_boxed_3267_ = lean_unbox(v_pu_3262_);
v_t_boxed_3268_ = lean_unbox(v_t_3263_);
v_res_3269_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_boxed_3267_, v_t_boxed_3268_, v_args_3264_, v___y_3265_);
lean_dec_ref(v___y_3265_);
return v_res_3269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(uint8_t v_pu_3270_, uint8_t v_t_3271_, lean_object* v_i_3272_, lean_object* v_as_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
lean_object* v___x_3277_; uint8_t v___x_3278_; 
v___x_3277_ = lean_array_get_size(v_as_3273_);
v___x_3278_ = lean_nat_dec_lt(v_i_3272_, v___x_3277_);
if (v___x_3278_ == 0)
{
lean_object* v___x_3279_; 
lean_dec(v_i_3272_);
v___x_3279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3279_, 0, v_as_3273_);
return v___x_3279_;
}
else
{
lean_object* v_a_3280_; lean_object* v_type_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; 
v_a_3280_ = lean_array_fget_borrowed(v_as_3273_, v_i_3272_);
v_type_3281_ = lean_ctor_get(v_a_3280_, 2);
lean_inc_ref(v_type_3281_);
v___x_3282_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3270_, v___y_3274_, v_t_3271_, v_type_3281_);
lean_inc(v_a_3280_);
v___x_3283_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_3270_, v_a_3280_, v___x_3282_, v___y_3275_);
if (lean_obj_tag(v___x_3283_) == 0)
{
lean_object* v_a_3284_; size_t v___x_3285_; size_t v___x_3286_; uint8_t v___x_3287_; 
v_a_3284_ = lean_ctor_get(v___x_3283_, 0);
lean_inc(v_a_3284_);
lean_dec_ref_known(v___x_3283_, 1);
v___x_3285_ = lean_ptr_addr(v_a_3280_);
v___x_3286_ = lean_ptr_addr(v_a_3284_);
v___x_3287_ = lean_usize_dec_eq(v___x_3285_, v___x_3286_);
if (v___x_3287_ == 0)
{
lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; 
v___x_3288_ = lean_unsigned_to_nat(1u);
v___x_3289_ = lean_nat_add(v_i_3272_, v___x_3288_);
v___x_3290_ = lean_array_fset(v_as_3273_, v_i_3272_, v_a_3284_);
lean_dec(v_i_3272_);
v_i_3272_ = v___x_3289_;
v_as_3273_ = v___x_3290_;
goto _start;
}
else
{
lean_object* v___x_3292_; lean_object* v___x_3293_; 
lean_dec(v_a_3284_);
v___x_3292_ = lean_unsigned_to_nat(1u);
v___x_3293_ = lean_nat_add(v_i_3272_, v___x_3292_);
lean_dec(v_i_3272_);
v_i_3272_ = v___x_3293_;
goto _start;
}
}
else
{
lean_object* v_a_3295_; lean_object* v___x_3297_; uint8_t v_isShared_3298_; uint8_t v_isSharedCheck_3302_; 
lean_dec_ref(v_as_3273_);
lean_dec(v_i_3272_);
v_a_3295_ = lean_ctor_get(v___x_3283_, 0);
v_isSharedCheck_3302_ = !lean_is_exclusive(v___x_3283_);
if (v_isSharedCheck_3302_ == 0)
{
v___x_3297_ = v___x_3283_;
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
else
{
lean_inc(v_a_3295_);
lean_dec(v___x_3283_);
v___x_3297_ = lean_box(0);
v_isShared_3298_ = v_isSharedCheck_3302_;
goto v_resetjp_3296_;
}
v_resetjp_3296_:
{
lean_object* v___x_3300_; 
if (v_isShared_3298_ == 0)
{
v___x_3300_ = v___x_3297_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v_a_3295_);
v___x_3300_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
return v___x_3300_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg___boxed(lean_object* v_pu_3303_, lean_object* v_t_3304_, lean_object* v_i_3305_, lean_object* v_as_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_){
_start:
{
uint8_t v_pu_boxed_3310_; uint8_t v_t_boxed_3311_; lean_object* v_res_3312_; 
v_pu_boxed_3310_ = lean_unbox(v_pu_3303_);
v_t_boxed_3311_ = lean_unbox(v_t_3304_);
v_res_3312_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(v_pu_boxed_3310_, v_t_boxed_3311_, v_i_3305_, v_as_3306_, v___y_3307_, v___y_3308_);
lean_dec(v___y_3308_);
lean_dec_ref(v___y_3307_);
return v_res_3312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(uint8_t v_pu_3313_, uint8_t v_t_3314_, lean_object* v_ps_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_){
_start:
{
lean_object* v___x_3322_; lean_object* v___x_3323_; 
v___x_3322_ = lean_unsigned_to_nat(0u);
v___x_3323_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(v_pu_3313_, v_t_3314_, v___x_3322_, v_ps_3315_, v___y_3316_, v___y_3318_);
return v___x_3323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg___boxed(lean_object* v_pu_3324_, lean_object* v_t_3325_, lean_object* v_ps_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_){
_start:
{
uint8_t v_pu_boxed_3333_; uint8_t v_t_boxed_3334_; lean_object* v_res_3335_; 
v_pu_boxed_3333_ = lean_unbox(v_pu_3324_);
v_t_boxed_3334_ = lean_unbox(v_t_3325_);
v_res_3335_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_boxed_3333_, v_t_boxed_3334_, v_ps_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_);
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec_ref(v___y_3328_);
lean_dec_ref(v___y_3327_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(uint8_t v_pu_3336_, uint8_t v_t_3337_, lean_object* v_decl_3338_, lean_object* v___y_3339_, lean_object* v___y_3340_){
_start:
{
lean_object* v_type_3342_; lean_object* v_value_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; 
v_type_3342_ = lean_ctor_get(v_decl_3338_, 2);
v_value_3343_ = lean_ctor_get(v_decl_3338_, 3);
lean_inc_ref(v_type_3342_);
v___x_3344_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3336_, v___y_3339_, v_t_3337_, v_type_3342_);
lean_inc(v_value_3343_);
v___x_3345_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_3336_, v___y_3339_, v_value_3343_, v_t_3337_);
v___x_3346_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_3336_, v_decl_3338_, v___x_3344_, v___x_3345_, v___y_3340_);
return v___x_3346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg___boxed(lean_object* v_pu_3347_, lean_object* v_t_3348_, lean_object* v_decl_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_){
_start:
{
uint8_t v_pu_boxed_3353_; uint8_t v_t_boxed_3354_; lean_object* v_res_3355_; 
v_pu_boxed_3353_ = lean_unbox(v_pu_3347_);
v_t_boxed_3354_ = lean_unbox(v_t_3348_);
v_res_3355_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(v_pu_boxed_3353_, v_t_boxed_3354_, v_decl_3349_, v___y_3350_, v___y_3351_);
lean_dec(v___y_3351_);
lean_dec_ref(v___y_3350_);
return v_res_3355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(uint8_t v_pu_3356_, uint8_t v_t_3357_, lean_object* v_i_3358_, lean_object* v_as_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_){
_start:
{
lean_object* v___x_3366_; uint8_t v___x_3367_; 
v___x_3366_ = lean_array_get_size(v_as_3359_);
v___x_3367_ = lean_nat_dec_lt(v_i_3358_, v___x_3366_);
if (v___x_3367_ == 0)
{
lean_object* v___x_3368_; 
lean_dec(v_i_3358_);
v___x_3368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3368_, 0, v_as_3359_);
return v___x_3368_;
}
else
{
lean_object* v_a_3369_; lean_object* v_a_3371_; 
v_a_3369_ = lean_array_fget_borrowed(v_as_3359_, v_i_3358_);
switch(lean_obj_tag(v_a_3369_))
{
case 0:
{
lean_object* v_params_3382_; lean_object* v_code_3383_; lean_object* v___x_3384_; 
v_params_3382_ = lean_ctor_get(v_a_3369_, 1);
v_code_3383_ = lean_ctor_get(v_a_3369_, 2);
lean_inc_ref(v_params_3382_);
v___x_3384_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_3356_, v_t_3357_, v_params_3382_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_);
if (lean_obj_tag(v___x_3384_) == 0)
{
lean_object* v_a_3385_; lean_object* v___x_3386_; 
v_a_3385_ = lean_ctor_get(v___x_3384_, 0);
lean_inc(v_a_3385_);
lean_dec_ref_known(v___x_3384_, 1);
lean_inc_ref(v_code_3383_);
v___x_3386_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3356_, v_t_3357_, v_code_3383_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_);
if (lean_obj_tag(v___x_3386_) == 0)
{
lean_object* v_a_3387_; lean_object* v___x_3388_; 
v_a_3387_ = lean_ctor_get(v___x_3386_, 0);
lean_inc(v_a_3387_);
lean_dec_ref_known(v___x_3386_, 1);
lean_inc_ref(v_a_3369_);
v___x_3388_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(v_pu_3356_, v_a_3369_, v_a_3385_, v_a_3387_);
v_a_3371_ = v___x_3388_;
goto v___jp_3370_;
}
else
{
lean_object* v_a_3389_; lean_object* v___x_3391_; uint8_t v_isShared_3392_; uint8_t v_isSharedCheck_3396_; 
lean_dec(v_a_3385_);
lean_dec_ref(v_as_3359_);
lean_dec(v_i_3358_);
v_a_3389_ = lean_ctor_get(v___x_3386_, 0);
v_isSharedCheck_3396_ = !lean_is_exclusive(v___x_3386_);
if (v_isSharedCheck_3396_ == 0)
{
v___x_3391_ = v___x_3386_;
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
else
{
lean_inc(v_a_3389_);
lean_dec(v___x_3386_);
v___x_3391_ = lean_box(0);
v_isShared_3392_ = v_isSharedCheck_3396_;
goto v_resetjp_3390_;
}
v_resetjp_3390_:
{
lean_object* v___x_3394_; 
if (v_isShared_3392_ == 0)
{
v___x_3394_ = v___x_3391_;
goto v_reusejp_3393_;
}
else
{
lean_object* v_reuseFailAlloc_3395_; 
v_reuseFailAlloc_3395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3395_, 0, v_a_3389_);
v___x_3394_ = v_reuseFailAlloc_3395_;
goto v_reusejp_3393_;
}
v_reusejp_3393_:
{
return v___x_3394_;
}
}
}
}
else
{
lean_object* v_a_3397_; lean_object* v___x_3399_; uint8_t v_isShared_3400_; uint8_t v_isSharedCheck_3404_; 
lean_dec_ref(v_as_3359_);
lean_dec(v_i_3358_);
v_a_3397_ = lean_ctor_get(v___x_3384_, 0);
v_isSharedCheck_3404_ = !lean_is_exclusive(v___x_3384_);
if (v_isSharedCheck_3404_ == 0)
{
v___x_3399_ = v___x_3384_;
v_isShared_3400_ = v_isSharedCheck_3404_;
goto v_resetjp_3398_;
}
else
{
lean_inc(v_a_3397_);
lean_dec(v___x_3384_);
v___x_3399_ = lean_box(0);
v_isShared_3400_ = v_isSharedCheck_3404_;
goto v_resetjp_3398_;
}
v_resetjp_3398_:
{
lean_object* v___x_3402_; 
if (v_isShared_3400_ == 0)
{
v___x_3402_ = v___x_3399_;
goto v_reusejp_3401_;
}
else
{
lean_object* v_reuseFailAlloc_3403_; 
v_reuseFailAlloc_3403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3403_, 0, v_a_3397_);
v___x_3402_ = v_reuseFailAlloc_3403_;
goto v_reusejp_3401_;
}
v_reusejp_3401_:
{
return v___x_3402_;
}
}
}
}
case 1:
{
lean_object* v_code_3405_; lean_object* v___x_3406_; 
v_code_3405_ = lean_ctor_get(v_a_3369_, 1);
lean_inc_ref(v_code_3405_);
v___x_3406_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3356_, v_t_3357_, v_code_3405_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_);
if (lean_obj_tag(v___x_3406_) == 0)
{
lean_object* v_a_3407_; lean_object* v___x_3408_; 
v_a_3407_ = lean_ctor_get(v___x_3406_, 0);
lean_inc(v_a_3407_);
lean_dec_ref_known(v___x_3406_, 1);
lean_inc_ref(v_a_3369_);
v___x_3408_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_3369_, v_a_3407_);
v_a_3371_ = v___x_3408_;
goto v___jp_3370_;
}
else
{
lean_object* v_a_3409_; lean_object* v___x_3411_; uint8_t v_isShared_3412_; uint8_t v_isSharedCheck_3416_; 
lean_dec_ref(v_as_3359_);
lean_dec(v_i_3358_);
v_a_3409_ = lean_ctor_get(v___x_3406_, 0);
v_isSharedCheck_3416_ = !lean_is_exclusive(v___x_3406_);
if (v_isSharedCheck_3416_ == 0)
{
v___x_3411_ = v___x_3406_;
v_isShared_3412_ = v_isSharedCheck_3416_;
goto v_resetjp_3410_;
}
else
{
lean_inc(v_a_3409_);
lean_dec(v___x_3406_);
v___x_3411_ = lean_box(0);
v_isShared_3412_ = v_isSharedCheck_3416_;
goto v_resetjp_3410_;
}
v_resetjp_3410_:
{
lean_object* v___x_3414_; 
if (v_isShared_3412_ == 0)
{
v___x_3414_ = v___x_3411_;
goto v_reusejp_3413_;
}
else
{
lean_object* v_reuseFailAlloc_3415_; 
v_reuseFailAlloc_3415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3415_, 0, v_a_3409_);
v___x_3414_ = v_reuseFailAlloc_3415_;
goto v_reusejp_3413_;
}
v_reusejp_3413_:
{
return v___x_3414_;
}
}
}
}
default: 
{
lean_object* v_code_3417_; lean_object* v___x_3418_; 
v_code_3417_ = lean_ctor_get(v_a_3369_, 0);
lean_inc_ref(v_code_3417_);
v___x_3418_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3356_, v_t_3357_, v_code_3417_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_);
if (lean_obj_tag(v___x_3418_) == 0)
{
lean_object* v_a_3419_; lean_object* v___x_3420_; 
v_a_3419_ = lean_ctor_get(v___x_3418_, 0);
lean_inc(v_a_3419_);
lean_dec_ref_known(v___x_3418_, 1);
lean_inc_ref(v_a_3369_);
v___x_3420_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_3369_, v_a_3419_);
v_a_3371_ = v___x_3420_;
goto v___jp_3370_;
}
else
{
lean_object* v_a_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3428_; 
lean_dec_ref(v_as_3359_);
lean_dec(v_i_3358_);
v_a_3421_ = lean_ctor_get(v___x_3418_, 0);
v_isSharedCheck_3428_ = !lean_is_exclusive(v___x_3418_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3423_ = v___x_3418_;
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_a_3421_);
lean_dec(v___x_3418_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v___x_3426_; 
if (v_isShared_3424_ == 0)
{
v___x_3426_ = v___x_3423_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v_a_3421_);
v___x_3426_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
return v___x_3426_;
}
}
}
}
}
v___jp_3370_:
{
size_t v___x_3372_; size_t v___x_3373_; uint8_t v___x_3374_; 
v___x_3372_ = lean_ptr_addr(v_a_3369_);
v___x_3373_ = lean_ptr_addr(v_a_3371_);
v___x_3374_ = lean_usize_dec_eq(v___x_3372_, v___x_3373_);
if (v___x_3374_ == 0)
{
lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3375_ = lean_unsigned_to_nat(1u);
v___x_3376_ = lean_nat_add(v_i_3358_, v___x_3375_);
v___x_3377_ = lean_array_fset(v_as_3359_, v_i_3358_, v_a_3371_);
lean_dec(v_i_3358_);
v_i_3358_ = v___x_3376_;
v_as_3359_ = v___x_3377_;
goto _start;
}
else
{
lean_object* v___x_3379_; lean_object* v___x_3380_; 
lean_dec_ref(v_a_3371_);
v___x_3379_ = lean_unsigned_to_nat(1u);
v___x_3380_ = lean_nat_add(v_i_3358_, v___x_3379_);
lean_dec(v_i_3358_);
v_i_3358_ = v___x_3380_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCodeImp(uint8_t v_pu_3429_, uint8_t v_t_3430_, lean_object* v_code_3431_, lean_object* v_a_3432_, lean_object* v_a_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_){
_start:
{
switch(lean_obj_tag(v_code_3431_))
{
case 0:
{
lean_object* v_decl_3438_; lean_object* v_k_3439_; lean_object* v___x_3440_; 
v_decl_3438_ = lean_ctor_get(v_code_3431_, 0);
v_k_3439_ = lean_ctor_get(v_code_3431_, 1);
lean_inc_ref(v_decl_3438_);
v___x_3440_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(v_pu_3429_, v_t_3430_, v_decl_3438_, v_a_3432_, v_a_3434_);
if (lean_obj_tag(v___x_3440_) == 0)
{
lean_object* v_a_3441_; lean_object* v___x_3442_; 
v_a_3441_ = lean_ctor_get(v___x_3440_, 0);
lean_inc(v_a_3441_);
lean_dec_ref_known(v___x_3440_, 1);
lean_inc_ref(v_k_3439_);
v___x_3442_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_3439_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_3442_) == 0)
{
lean_object* v_a_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3480_; 
v_a_3443_ = lean_ctor_get(v___x_3442_, 0);
v_isSharedCheck_3480_ = !lean_is_exclusive(v___x_3442_);
if (v_isSharedCheck_3480_ == 0)
{
v___x_3445_ = v___x_3442_;
v_isShared_3446_ = v_isSharedCheck_3480_;
goto v_resetjp_3444_;
}
else
{
lean_inc(v_a_3443_);
lean_dec(v___x_3442_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3480_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
size_t v___x_3447_; size_t v___x_3448_; uint8_t v___x_3449_; 
v___x_3447_ = lean_ptr_addr(v_k_3439_);
v___x_3448_ = lean_ptr_addr(v_a_3443_);
v___x_3449_ = lean_usize_dec_eq(v___x_3447_, v___x_3448_);
if (v___x_3449_ == 0)
{
lean_object* v___x_3451_; uint8_t v_isShared_3452_; uint8_t v_isSharedCheck_3459_; 
v_isSharedCheck_3459_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3459_ == 0)
{
lean_object* v_unused_3460_; lean_object* v_unused_3461_; 
v_unused_3460_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3460_);
v_unused_3461_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3461_);
v___x_3451_ = v_code_3431_;
v_isShared_3452_ = v_isSharedCheck_3459_;
goto v_resetjp_3450_;
}
else
{
lean_dec(v_code_3431_);
v___x_3451_ = lean_box(0);
v_isShared_3452_ = v_isSharedCheck_3459_;
goto v_resetjp_3450_;
}
v_resetjp_3450_:
{
lean_object* v___x_3454_; 
if (v_isShared_3452_ == 0)
{
lean_ctor_set(v___x_3451_, 1, v_a_3443_);
lean_ctor_set(v___x_3451_, 0, v_a_3441_);
v___x_3454_ = v___x_3451_;
goto v_reusejp_3453_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v_a_3441_);
lean_ctor_set(v_reuseFailAlloc_3458_, 1, v_a_3443_);
v___x_3454_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3453_;
}
v_reusejp_3453_:
{
lean_object* v___x_3456_; 
if (v_isShared_3446_ == 0)
{
lean_ctor_set(v___x_3445_, 0, v___x_3454_);
v___x_3456_ = v___x_3445_;
goto v_reusejp_3455_;
}
else
{
lean_object* v_reuseFailAlloc_3457_; 
v_reuseFailAlloc_3457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3457_, 0, v___x_3454_);
v___x_3456_ = v_reuseFailAlloc_3457_;
goto v_reusejp_3455_;
}
v_reusejp_3455_:
{
return v___x_3456_;
}
}
}
}
else
{
size_t v___x_3462_; size_t v___x_3463_; uint8_t v___x_3464_; 
v___x_3462_ = lean_ptr_addr(v_decl_3438_);
v___x_3463_ = lean_ptr_addr(v_a_3441_);
v___x_3464_ = lean_usize_dec_eq(v___x_3462_, v___x_3463_);
if (v___x_3464_ == 0)
{
lean_object* v___x_3466_; uint8_t v_isShared_3467_; uint8_t v_isSharedCheck_3474_; 
v_isSharedCheck_3474_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3474_ == 0)
{
lean_object* v_unused_3475_; lean_object* v_unused_3476_; 
v_unused_3475_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3475_);
v_unused_3476_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3476_);
v___x_3466_ = v_code_3431_;
v_isShared_3467_ = v_isSharedCheck_3474_;
goto v_resetjp_3465_;
}
else
{
lean_dec(v_code_3431_);
v___x_3466_ = lean_box(0);
v_isShared_3467_ = v_isSharedCheck_3474_;
goto v_resetjp_3465_;
}
v_resetjp_3465_:
{
lean_object* v___x_3469_; 
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 1, v_a_3443_);
lean_ctor_set(v___x_3466_, 0, v_a_3441_);
v___x_3469_ = v___x_3466_;
goto v_reusejp_3468_;
}
else
{
lean_object* v_reuseFailAlloc_3473_; 
v_reuseFailAlloc_3473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3473_, 0, v_a_3441_);
lean_ctor_set(v_reuseFailAlloc_3473_, 1, v_a_3443_);
v___x_3469_ = v_reuseFailAlloc_3473_;
goto v_reusejp_3468_;
}
v_reusejp_3468_:
{
lean_object* v___x_3471_; 
if (v_isShared_3446_ == 0)
{
lean_ctor_set(v___x_3445_, 0, v___x_3469_);
v___x_3471_ = v___x_3445_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3472_; 
v_reuseFailAlloc_3472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3472_, 0, v___x_3469_);
v___x_3471_ = v_reuseFailAlloc_3472_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
return v___x_3471_;
}
}
}
}
else
{
lean_object* v___x_3478_; 
lean_dec(v_a_3443_);
lean_dec(v_a_3441_);
if (v_isShared_3446_ == 0)
{
lean_ctor_set(v___x_3445_, 0, v_code_3431_);
v___x_3478_ = v___x_3445_;
goto v_reusejp_3477_;
}
else
{
lean_object* v_reuseFailAlloc_3479_; 
v_reuseFailAlloc_3479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3479_, 0, v_code_3431_);
v___x_3478_ = v_reuseFailAlloc_3479_;
goto v_reusejp_3477_;
}
v_reusejp_3477_:
{
return v___x_3478_;
}
}
}
}
}
else
{
lean_dec(v_a_3441_);
lean_dec_ref_known(v_code_3431_, 2);
return v___x_3442_;
}
}
else
{
lean_object* v_a_3481_; lean_object* v___x_3483_; uint8_t v_isShared_3484_; uint8_t v_isSharedCheck_3488_; 
lean_dec_ref_known(v_code_3431_, 2);
v_a_3481_ = lean_ctor_get(v___x_3440_, 0);
v_isSharedCheck_3488_ = !lean_is_exclusive(v___x_3440_);
if (v_isSharedCheck_3488_ == 0)
{
v___x_3483_ = v___x_3440_;
v_isShared_3484_ = v_isSharedCheck_3488_;
goto v_resetjp_3482_;
}
else
{
lean_inc(v_a_3481_);
lean_dec(v___x_3440_);
v___x_3483_ = lean_box(0);
v_isShared_3484_ = v_isSharedCheck_3488_;
goto v_resetjp_3482_;
}
v_resetjp_3482_:
{
lean_object* v___x_3486_; 
if (v_isShared_3484_ == 0)
{
v___x_3486_ = v___x_3483_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3487_; 
v_reuseFailAlloc_3487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3487_, 0, v_a_3481_);
v___x_3486_ = v_reuseFailAlloc_3487_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
return v___x_3486_;
}
}
}
}
case 1:
{
lean_object* v_decl_3489_; lean_object* v_k_3490_; lean_object* v___x_3491_; 
v_decl_3489_ = lean_ctor_get(v_code_3431_, 0);
v_k_3490_ = lean_ctor_get(v_code_3431_, 1);
lean_inc_ref(v_decl_3489_);
v___x_3491_ = l_Lean_Compiler_LCNF_normFunDeclImp(v_pu_3429_, v_t_3430_, v_decl_3489_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_3491_) == 0)
{
lean_object* v_a_3492_; lean_object* v___x_3493_; 
v_a_3492_ = lean_ctor_get(v___x_3491_, 0);
lean_inc(v_a_3492_);
lean_dec_ref_known(v___x_3491_, 1);
lean_inc_ref(v_k_3490_);
v___x_3493_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_3490_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_3493_) == 0)
{
lean_object* v_a_3494_; lean_object* v___x_3496_; uint8_t v_isShared_3497_; uint8_t v_isSharedCheck_3531_; 
v_a_3494_ = lean_ctor_get(v___x_3493_, 0);
v_isSharedCheck_3531_ = !lean_is_exclusive(v___x_3493_);
if (v_isSharedCheck_3531_ == 0)
{
v___x_3496_ = v___x_3493_;
v_isShared_3497_ = v_isSharedCheck_3531_;
goto v_resetjp_3495_;
}
else
{
lean_inc(v_a_3494_);
lean_dec(v___x_3493_);
v___x_3496_ = lean_box(0);
v_isShared_3497_ = v_isSharedCheck_3531_;
goto v_resetjp_3495_;
}
v_resetjp_3495_:
{
size_t v___x_3498_; size_t v___x_3499_; uint8_t v___x_3500_; 
v___x_3498_ = lean_ptr_addr(v_k_3490_);
v___x_3499_ = lean_ptr_addr(v_a_3494_);
v___x_3500_ = lean_usize_dec_eq(v___x_3498_, v___x_3499_);
if (v___x_3500_ == 0)
{
lean_object* v___x_3502_; uint8_t v_isShared_3503_; uint8_t v_isSharedCheck_3510_; 
v_isSharedCheck_3510_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3510_ == 0)
{
lean_object* v_unused_3511_; lean_object* v_unused_3512_; 
v_unused_3511_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3511_);
v_unused_3512_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3512_);
v___x_3502_ = v_code_3431_;
v_isShared_3503_ = v_isSharedCheck_3510_;
goto v_resetjp_3501_;
}
else
{
lean_dec(v_code_3431_);
v___x_3502_ = lean_box(0);
v_isShared_3503_ = v_isSharedCheck_3510_;
goto v_resetjp_3501_;
}
v_resetjp_3501_:
{
lean_object* v___x_3505_; 
if (v_isShared_3503_ == 0)
{
lean_ctor_set(v___x_3502_, 1, v_a_3494_);
lean_ctor_set(v___x_3502_, 0, v_a_3492_);
v___x_3505_ = v___x_3502_;
goto v_reusejp_3504_;
}
else
{
lean_object* v_reuseFailAlloc_3509_; 
v_reuseFailAlloc_3509_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3509_, 0, v_a_3492_);
lean_ctor_set(v_reuseFailAlloc_3509_, 1, v_a_3494_);
v___x_3505_ = v_reuseFailAlloc_3509_;
goto v_reusejp_3504_;
}
v_reusejp_3504_:
{
lean_object* v___x_3507_; 
if (v_isShared_3497_ == 0)
{
lean_ctor_set(v___x_3496_, 0, v___x_3505_);
v___x_3507_ = v___x_3496_;
goto v_reusejp_3506_;
}
else
{
lean_object* v_reuseFailAlloc_3508_; 
v_reuseFailAlloc_3508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3508_, 0, v___x_3505_);
v___x_3507_ = v_reuseFailAlloc_3508_;
goto v_reusejp_3506_;
}
v_reusejp_3506_:
{
return v___x_3507_;
}
}
}
}
else
{
size_t v___x_3513_; size_t v___x_3514_; uint8_t v___x_3515_; 
v___x_3513_ = lean_ptr_addr(v_decl_3489_);
v___x_3514_ = lean_ptr_addr(v_a_3492_);
v___x_3515_ = lean_usize_dec_eq(v___x_3513_, v___x_3514_);
if (v___x_3515_ == 0)
{
lean_object* v___x_3517_; uint8_t v_isShared_3518_; uint8_t v_isSharedCheck_3525_; 
v_isSharedCheck_3525_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3525_ == 0)
{
lean_object* v_unused_3526_; lean_object* v_unused_3527_; 
v_unused_3526_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3526_);
v_unused_3527_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3527_);
v___x_3517_ = v_code_3431_;
v_isShared_3518_ = v_isSharedCheck_3525_;
goto v_resetjp_3516_;
}
else
{
lean_dec(v_code_3431_);
v___x_3517_ = lean_box(0);
v_isShared_3518_ = v_isSharedCheck_3525_;
goto v_resetjp_3516_;
}
v_resetjp_3516_:
{
lean_object* v___x_3520_; 
if (v_isShared_3518_ == 0)
{
lean_ctor_set(v___x_3517_, 1, v_a_3494_);
lean_ctor_set(v___x_3517_, 0, v_a_3492_);
v___x_3520_ = v___x_3517_;
goto v_reusejp_3519_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v_a_3492_);
lean_ctor_set(v_reuseFailAlloc_3524_, 1, v_a_3494_);
v___x_3520_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3519_;
}
v_reusejp_3519_:
{
lean_object* v___x_3522_; 
if (v_isShared_3497_ == 0)
{
lean_ctor_set(v___x_3496_, 0, v___x_3520_);
v___x_3522_ = v___x_3496_;
goto v_reusejp_3521_;
}
else
{
lean_object* v_reuseFailAlloc_3523_; 
v_reuseFailAlloc_3523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3523_, 0, v___x_3520_);
v___x_3522_ = v_reuseFailAlloc_3523_;
goto v_reusejp_3521_;
}
v_reusejp_3521_:
{
return v___x_3522_;
}
}
}
}
else
{
lean_object* v___x_3529_; 
lean_dec(v_a_3494_);
lean_dec(v_a_3492_);
if (v_isShared_3497_ == 0)
{
lean_ctor_set(v___x_3496_, 0, v_code_3431_);
v___x_3529_ = v___x_3496_;
goto v_reusejp_3528_;
}
else
{
lean_object* v_reuseFailAlloc_3530_; 
v_reuseFailAlloc_3530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3530_, 0, v_code_3431_);
v___x_3529_ = v_reuseFailAlloc_3530_;
goto v_reusejp_3528_;
}
v_reusejp_3528_:
{
return v___x_3529_;
}
}
}
}
}
else
{
lean_dec(v_a_3492_);
lean_dec_ref_known(v_code_3431_, 2);
return v___x_3493_;
}
}
else
{
lean_object* v_a_3532_; lean_object* v___x_3534_; uint8_t v_isShared_3535_; uint8_t v_isSharedCheck_3539_; 
lean_dec_ref_known(v_code_3431_, 2);
v_a_3532_ = lean_ctor_get(v___x_3491_, 0);
v_isSharedCheck_3539_ = !lean_is_exclusive(v___x_3491_);
if (v_isSharedCheck_3539_ == 0)
{
v___x_3534_ = v___x_3491_;
v_isShared_3535_ = v_isSharedCheck_3539_;
goto v_resetjp_3533_;
}
else
{
lean_inc(v_a_3532_);
lean_dec(v___x_3491_);
v___x_3534_ = lean_box(0);
v_isShared_3535_ = v_isSharedCheck_3539_;
goto v_resetjp_3533_;
}
v_resetjp_3533_:
{
lean_object* v___x_3537_; 
if (v_isShared_3535_ == 0)
{
v___x_3537_ = v___x_3534_;
goto v_reusejp_3536_;
}
else
{
lean_object* v_reuseFailAlloc_3538_; 
v_reuseFailAlloc_3538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3538_, 0, v_a_3532_);
v___x_3537_ = v_reuseFailAlloc_3538_;
goto v_reusejp_3536_;
}
v_reusejp_3536_:
{
return v___x_3537_;
}
}
}
}
case 2:
{
lean_object* v_decl_3540_; lean_object* v_k_3541_; lean_object* v___x_3542_; 
v_decl_3540_ = lean_ctor_get(v_code_3431_, 0);
v_k_3541_ = lean_ctor_get(v_code_3431_, 1);
lean_inc_ref(v_decl_3540_);
v___x_3542_ = l_Lean_Compiler_LCNF_normFunDeclImp(v_pu_3429_, v_t_3430_, v_decl_3540_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_3542_) == 0)
{
lean_object* v_a_3543_; lean_object* v___x_3544_; 
v_a_3543_ = lean_ctor_get(v___x_3542_, 0);
lean_inc(v_a_3543_);
lean_dec_ref_known(v___x_3542_, 1);
lean_inc_ref(v_k_3541_);
v___x_3544_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_3541_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_3544_) == 0)
{
lean_object* v_a_3545_; lean_object* v___x_3547_; uint8_t v_isShared_3548_; uint8_t v_isSharedCheck_3582_; 
v_a_3545_ = lean_ctor_get(v___x_3544_, 0);
v_isSharedCheck_3582_ = !lean_is_exclusive(v___x_3544_);
if (v_isSharedCheck_3582_ == 0)
{
v___x_3547_ = v___x_3544_;
v_isShared_3548_ = v_isSharedCheck_3582_;
goto v_resetjp_3546_;
}
else
{
lean_inc(v_a_3545_);
lean_dec(v___x_3544_);
v___x_3547_ = lean_box(0);
v_isShared_3548_ = v_isSharedCheck_3582_;
goto v_resetjp_3546_;
}
v_resetjp_3546_:
{
size_t v___x_3549_; size_t v___x_3550_; uint8_t v___x_3551_; 
v___x_3549_ = lean_ptr_addr(v_k_3541_);
v___x_3550_ = lean_ptr_addr(v_a_3545_);
v___x_3551_ = lean_usize_dec_eq(v___x_3549_, v___x_3550_);
if (v___x_3551_ == 0)
{
lean_object* v___x_3553_; uint8_t v_isShared_3554_; uint8_t v_isSharedCheck_3561_; 
v_isSharedCheck_3561_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3561_ == 0)
{
lean_object* v_unused_3562_; lean_object* v_unused_3563_; 
v_unused_3562_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3562_);
v_unused_3563_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3563_);
v___x_3553_ = v_code_3431_;
v_isShared_3554_ = v_isSharedCheck_3561_;
goto v_resetjp_3552_;
}
else
{
lean_dec(v_code_3431_);
v___x_3553_ = lean_box(0);
v_isShared_3554_ = v_isSharedCheck_3561_;
goto v_resetjp_3552_;
}
v_resetjp_3552_:
{
lean_object* v___x_3556_; 
if (v_isShared_3554_ == 0)
{
lean_ctor_set(v___x_3553_, 1, v_a_3545_);
lean_ctor_set(v___x_3553_, 0, v_a_3543_);
v___x_3556_ = v___x_3553_;
goto v_reusejp_3555_;
}
else
{
lean_object* v_reuseFailAlloc_3560_; 
v_reuseFailAlloc_3560_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3560_, 0, v_a_3543_);
lean_ctor_set(v_reuseFailAlloc_3560_, 1, v_a_3545_);
v___x_3556_ = v_reuseFailAlloc_3560_;
goto v_reusejp_3555_;
}
v_reusejp_3555_:
{
lean_object* v___x_3558_; 
if (v_isShared_3548_ == 0)
{
lean_ctor_set(v___x_3547_, 0, v___x_3556_);
v___x_3558_ = v___x_3547_;
goto v_reusejp_3557_;
}
else
{
lean_object* v_reuseFailAlloc_3559_; 
v_reuseFailAlloc_3559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3559_, 0, v___x_3556_);
v___x_3558_ = v_reuseFailAlloc_3559_;
goto v_reusejp_3557_;
}
v_reusejp_3557_:
{
return v___x_3558_;
}
}
}
}
else
{
size_t v___x_3564_; size_t v___x_3565_; uint8_t v___x_3566_; 
v___x_3564_ = lean_ptr_addr(v_decl_3540_);
v___x_3565_ = lean_ptr_addr(v_a_3543_);
v___x_3566_ = lean_usize_dec_eq(v___x_3564_, v___x_3565_);
if (v___x_3566_ == 0)
{
lean_object* v___x_3568_; uint8_t v_isShared_3569_; uint8_t v_isSharedCheck_3576_; 
v_isSharedCheck_3576_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3576_ == 0)
{
lean_object* v_unused_3577_; lean_object* v_unused_3578_; 
v_unused_3577_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3577_);
v_unused_3578_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3578_);
v___x_3568_ = v_code_3431_;
v_isShared_3569_ = v_isSharedCheck_3576_;
goto v_resetjp_3567_;
}
else
{
lean_dec(v_code_3431_);
v___x_3568_ = lean_box(0);
v_isShared_3569_ = v_isSharedCheck_3576_;
goto v_resetjp_3567_;
}
v_resetjp_3567_:
{
lean_object* v___x_3571_; 
if (v_isShared_3569_ == 0)
{
lean_ctor_set(v___x_3568_, 1, v_a_3545_);
lean_ctor_set(v___x_3568_, 0, v_a_3543_);
v___x_3571_ = v___x_3568_;
goto v_reusejp_3570_;
}
else
{
lean_object* v_reuseFailAlloc_3575_; 
v_reuseFailAlloc_3575_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3575_, 0, v_a_3543_);
lean_ctor_set(v_reuseFailAlloc_3575_, 1, v_a_3545_);
v___x_3571_ = v_reuseFailAlloc_3575_;
goto v_reusejp_3570_;
}
v_reusejp_3570_:
{
lean_object* v___x_3573_; 
if (v_isShared_3548_ == 0)
{
lean_ctor_set(v___x_3547_, 0, v___x_3571_);
v___x_3573_ = v___x_3547_;
goto v_reusejp_3572_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v___x_3571_);
v___x_3573_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3572_;
}
v_reusejp_3572_:
{
return v___x_3573_;
}
}
}
}
else
{
lean_object* v___x_3580_; 
lean_dec(v_a_3545_);
lean_dec(v_a_3543_);
if (v_isShared_3548_ == 0)
{
lean_ctor_set(v___x_3547_, 0, v_code_3431_);
v___x_3580_ = v___x_3547_;
goto v_reusejp_3579_;
}
else
{
lean_object* v_reuseFailAlloc_3581_; 
v_reuseFailAlloc_3581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3581_, 0, v_code_3431_);
v___x_3580_ = v_reuseFailAlloc_3581_;
goto v_reusejp_3579_;
}
v_reusejp_3579_:
{
return v___x_3580_;
}
}
}
}
}
else
{
lean_dec(v_a_3543_);
lean_dec_ref_known(v_code_3431_, 2);
return v___x_3544_;
}
}
else
{
lean_object* v_a_3583_; lean_object* v___x_3585_; uint8_t v_isShared_3586_; uint8_t v_isSharedCheck_3590_; 
lean_dec_ref_known(v_code_3431_, 2);
v_a_3583_ = lean_ctor_get(v___x_3542_, 0);
v_isSharedCheck_3590_ = !lean_is_exclusive(v___x_3542_);
if (v_isSharedCheck_3590_ == 0)
{
v___x_3585_ = v___x_3542_;
v_isShared_3586_ = v_isSharedCheck_3590_;
goto v_resetjp_3584_;
}
else
{
lean_inc(v_a_3583_);
lean_dec(v___x_3542_);
v___x_3585_ = lean_box(0);
v_isShared_3586_ = v_isSharedCheck_3590_;
goto v_resetjp_3584_;
}
v_resetjp_3584_:
{
lean_object* v___x_3588_; 
if (v_isShared_3586_ == 0)
{
v___x_3588_ = v___x_3585_;
goto v_reusejp_3587_;
}
else
{
lean_object* v_reuseFailAlloc_3589_; 
v_reuseFailAlloc_3589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3589_, 0, v_a_3583_);
v___x_3588_ = v_reuseFailAlloc_3589_;
goto v_reusejp_3587_;
}
v_reusejp_3587_:
{
return v___x_3588_;
}
}
}
}
case 3:
{
lean_object* v_fvarId_3591_; lean_object* v_args_3592_; lean_object* v___x_3593_; 
v_fvarId_3591_ = lean_ctor_get(v_code_3431_, 0);
v_args_3592_ = lean_ctor_get(v_code_3431_, 1);
lean_inc(v_fvarId_3591_);
v___x_3593_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_fvarId_3591_, v_t_3430_);
if (lean_obj_tag(v___x_3593_) == 0)
{
lean_object* v_fvarId_3594_; lean_object* v___x_3595_; 
v_fvarId_3594_ = lean_ctor_get(v___x_3593_, 0);
lean_inc(v_fvarId_3594_);
lean_dec_ref_known(v___x_3593_, 1);
lean_inc_ref(v_args_3592_);
v___x_3595_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_3429_, v_t_3430_, v_args_3592_, v_a_3432_);
if (lean_obj_tag(v___x_3595_) == 0)
{
lean_object* v_a_3596_; lean_object* v___x_3598_; uint8_t v_isShared_3599_; uint8_t v_isSharedCheck_3631_; 
v_a_3596_ = lean_ctor_get(v___x_3595_, 0);
v_isSharedCheck_3631_ = !lean_is_exclusive(v___x_3595_);
if (v_isSharedCheck_3631_ == 0)
{
v___x_3598_ = v___x_3595_;
v_isShared_3599_ = v_isSharedCheck_3631_;
goto v_resetjp_3597_;
}
else
{
lean_inc(v_a_3596_);
lean_dec(v___x_3595_);
v___x_3598_ = lean_box(0);
v_isShared_3599_ = v_isSharedCheck_3631_;
goto v_resetjp_3597_;
}
v_resetjp_3597_:
{
uint8_t v___x_3600_; 
v___x_3600_ = l_Lean_instBEqFVarId_beq(v_fvarId_3591_, v_fvarId_3594_);
if (v___x_3600_ == 0)
{
lean_object* v___x_3602_; uint8_t v_isShared_3603_; uint8_t v_isSharedCheck_3610_; 
v_isSharedCheck_3610_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3610_ == 0)
{
lean_object* v_unused_3611_; lean_object* v_unused_3612_; 
v_unused_3611_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3611_);
v_unused_3612_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3612_);
v___x_3602_ = v_code_3431_;
v_isShared_3603_ = v_isSharedCheck_3610_;
goto v_resetjp_3601_;
}
else
{
lean_dec(v_code_3431_);
v___x_3602_ = lean_box(0);
v_isShared_3603_ = v_isSharedCheck_3610_;
goto v_resetjp_3601_;
}
v_resetjp_3601_:
{
lean_object* v___x_3605_; 
if (v_isShared_3603_ == 0)
{
lean_ctor_set(v___x_3602_, 1, v_a_3596_);
lean_ctor_set(v___x_3602_, 0, v_fvarId_3594_);
v___x_3605_ = v___x_3602_;
goto v_reusejp_3604_;
}
else
{
lean_object* v_reuseFailAlloc_3609_; 
v_reuseFailAlloc_3609_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3609_, 0, v_fvarId_3594_);
lean_ctor_set(v_reuseFailAlloc_3609_, 1, v_a_3596_);
v___x_3605_ = v_reuseFailAlloc_3609_;
goto v_reusejp_3604_;
}
v_reusejp_3604_:
{
lean_object* v___x_3607_; 
if (v_isShared_3599_ == 0)
{
lean_ctor_set(v___x_3598_, 0, v___x_3605_);
v___x_3607_ = v___x_3598_;
goto v_reusejp_3606_;
}
else
{
lean_object* v_reuseFailAlloc_3608_; 
v_reuseFailAlloc_3608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3608_, 0, v___x_3605_);
v___x_3607_ = v_reuseFailAlloc_3608_;
goto v_reusejp_3606_;
}
v_reusejp_3606_:
{
return v___x_3607_;
}
}
}
}
else
{
size_t v___x_3613_; size_t v___x_3614_; uint8_t v___x_3615_; 
v___x_3613_ = lean_ptr_addr(v_args_3592_);
v___x_3614_ = lean_ptr_addr(v_a_3596_);
v___x_3615_ = lean_usize_dec_eq(v___x_3613_, v___x_3614_);
if (v___x_3615_ == 0)
{
lean_object* v___x_3617_; uint8_t v_isShared_3618_; uint8_t v_isSharedCheck_3625_; 
v_isSharedCheck_3625_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3625_ == 0)
{
lean_object* v_unused_3626_; lean_object* v_unused_3627_; 
v_unused_3626_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3626_);
v_unused_3627_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3627_);
v___x_3617_ = v_code_3431_;
v_isShared_3618_ = v_isSharedCheck_3625_;
goto v_resetjp_3616_;
}
else
{
lean_dec(v_code_3431_);
v___x_3617_ = lean_box(0);
v_isShared_3618_ = v_isSharedCheck_3625_;
goto v_resetjp_3616_;
}
v_resetjp_3616_:
{
lean_object* v___x_3620_; 
if (v_isShared_3618_ == 0)
{
lean_ctor_set(v___x_3617_, 1, v_a_3596_);
lean_ctor_set(v___x_3617_, 0, v_fvarId_3594_);
v___x_3620_ = v___x_3617_;
goto v_reusejp_3619_;
}
else
{
lean_object* v_reuseFailAlloc_3624_; 
v_reuseFailAlloc_3624_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3624_, 0, v_fvarId_3594_);
lean_ctor_set(v_reuseFailAlloc_3624_, 1, v_a_3596_);
v___x_3620_ = v_reuseFailAlloc_3624_;
goto v_reusejp_3619_;
}
v_reusejp_3619_:
{
lean_object* v___x_3622_; 
if (v_isShared_3599_ == 0)
{
lean_ctor_set(v___x_3598_, 0, v___x_3620_);
v___x_3622_ = v___x_3598_;
goto v_reusejp_3621_;
}
else
{
lean_object* v_reuseFailAlloc_3623_; 
v_reuseFailAlloc_3623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3623_, 0, v___x_3620_);
v___x_3622_ = v_reuseFailAlloc_3623_;
goto v_reusejp_3621_;
}
v_reusejp_3621_:
{
return v___x_3622_;
}
}
}
}
else
{
lean_object* v___x_3629_; 
lean_dec(v_a_3596_);
lean_dec(v_fvarId_3594_);
if (v_isShared_3599_ == 0)
{
lean_ctor_set(v___x_3598_, 0, v_code_3431_);
v___x_3629_ = v___x_3598_;
goto v_reusejp_3628_;
}
else
{
lean_object* v_reuseFailAlloc_3630_; 
v_reuseFailAlloc_3630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3630_, 0, v_code_3431_);
v___x_3629_ = v_reuseFailAlloc_3630_;
goto v_reusejp_3628_;
}
v_reusejp_3628_:
{
return v___x_3629_;
}
}
}
}
}
else
{
lean_object* v_a_3632_; lean_object* v___x_3634_; uint8_t v_isShared_3635_; uint8_t v_isSharedCheck_3639_; 
lean_dec(v_fvarId_3594_);
lean_dec_ref_known(v_code_3431_, 2);
v_a_3632_ = lean_ctor_get(v___x_3595_, 0);
v_isSharedCheck_3639_ = !lean_is_exclusive(v___x_3595_);
if (v_isSharedCheck_3639_ == 0)
{
v___x_3634_ = v___x_3595_;
v_isShared_3635_ = v_isSharedCheck_3639_;
goto v_resetjp_3633_;
}
else
{
lean_inc(v_a_3632_);
lean_dec(v___x_3595_);
v___x_3634_ = lean_box(0);
v_isShared_3635_ = v_isSharedCheck_3639_;
goto v_resetjp_3633_;
}
v_resetjp_3633_:
{
lean_object* v___x_3637_; 
if (v_isShared_3635_ == 0)
{
v___x_3637_ = v___x_3634_;
goto v_reusejp_3636_;
}
else
{
lean_object* v_reuseFailAlloc_3638_; 
v_reuseFailAlloc_3638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3638_, 0, v_a_3632_);
v___x_3637_ = v_reuseFailAlloc_3638_;
goto v_reusejp_3636_;
}
v_reusejp_3636_:
{
return v___x_3637_;
}
}
}
}
else
{
lean_object* v___x_3640_; 
lean_dec_ref_known(v_code_3431_, 2);
v___x_3640_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_3640_;
}
}
case 4:
{
lean_object* v_cases_3641_; lean_object* v_typeName_3642_; lean_object* v_resultType_3643_; lean_object* v_discr_3644_; lean_object* v_alts_3645_; lean_object* v___x_3647_; uint8_t v_isShared_3648_; uint8_t v_isSharedCheck_3690_; 
v_cases_3641_ = lean_ctor_get(v_code_3431_, 0);
lean_inc_ref(v_cases_3641_);
v_typeName_3642_ = lean_ctor_get(v_cases_3641_, 0);
v_resultType_3643_ = lean_ctor_get(v_cases_3641_, 1);
v_discr_3644_ = lean_ctor_get(v_cases_3641_, 2);
v_alts_3645_ = lean_ctor_get(v_cases_3641_, 3);
v_isSharedCheck_3690_ = !lean_is_exclusive(v_cases_3641_);
if (v_isSharedCheck_3690_ == 0)
{
v___x_3647_ = v_cases_3641_;
v_isShared_3648_ = v_isSharedCheck_3690_;
goto v_resetjp_3646_;
}
else
{
lean_inc(v_alts_3645_);
lean_inc(v_discr_3644_);
lean_inc(v_resultType_3643_);
lean_inc(v_typeName_3642_);
lean_dec(v_cases_3641_);
v___x_3647_ = lean_box(0);
v_isShared_3648_ = v_isSharedCheck_3690_;
goto v_resetjp_3646_;
}
v_resetjp_3646_:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; 
lean_inc_ref(v_resultType_3643_);
v___x_3649_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3429_, v_a_3432_, v_t_3430_, v_resultType_3643_);
lean_inc(v_discr_3644_);
v___x_3650_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_discr_3644_, v_t_3430_);
if (lean_obj_tag(v___x_3650_) == 0)
{
lean_object* v_fvarId_3651_; lean_object* v___x_3653_; uint8_t v_isShared_3654_; uint8_t v_isSharedCheck_3688_; 
v_fvarId_3651_ = lean_ctor_get(v___x_3650_, 0);
v_isSharedCheck_3688_ = !lean_is_exclusive(v___x_3650_);
if (v_isSharedCheck_3688_ == 0)
{
v___x_3653_ = v___x_3650_;
v_isShared_3654_ = v_isSharedCheck_3688_;
goto v_resetjp_3652_;
}
else
{
lean_inc(v_fvarId_3651_);
lean_dec(v___x_3650_);
v___x_3653_ = lean_box(0);
v_isShared_3654_ = v_isSharedCheck_3688_;
goto v_resetjp_3652_;
}
v_resetjp_3652_:
{
lean_object* v___x_3655_; lean_object* v___x_3656_; 
v___x_3655_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_3645_);
v___x_3656_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(v_pu_3429_, v_t_3430_, v___x_3655_, v_alts_3645_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_3656_) == 0)
{
lean_object* v_a_3657_; lean_object* v___x_3659_; uint8_t v_isShared_3660_; uint8_t v_isSharedCheck_3679_; 
v_a_3657_ = lean_ctor_get(v___x_3656_, 0);
v_isSharedCheck_3679_ = !lean_is_exclusive(v___x_3656_);
if (v_isSharedCheck_3679_ == 0)
{
v___x_3659_ = v___x_3656_;
v_isShared_3660_ = v_isSharedCheck_3679_;
goto v_resetjp_3658_;
}
else
{
lean_inc(v_a_3657_);
lean_dec(v___x_3656_);
v___x_3659_ = lean_box(0);
v_isShared_3660_ = v_isSharedCheck_3679_;
goto v_resetjp_3658_;
}
v_resetjp_3658_:
{
size_t v___x_3671_; size_t v___x_3672_; uint8_t v___x_3673_; 
v___x_3671_ = lean_ptr_addr(v_alts_3645_);
lean_dec_ref(v_alts_3645_);
v___x_3672_ = lean_ptr_addr(v_a_3657_);
v___x_3673_ = lean_usize_dec_eq(v___x_3671_, v___x_3672_);
if (v___x_3673_ == 0)
{
lean_dec(v_discr_3644_);
lean_dec_ref(v_resultType_3643_);
lean_dec_ref_known(v_code_3431_, 1);
goto v___jp_3661_;
}
else
{
size_t v___x_3674_; size_t v___x_3675_; uint8_t v___x_3676_; 
v___x_3674_ = lean_ptr_addr(v_resultType_3643_);
lean_dec_ref(v_resultType_3643_);
v___x_3675_ = lean_ptr_addr(v___x_3649_);
v___x_3676_ = lean_usize_dec_eq(v___x_3674_, v___x_3675_);
if (v___x_3676_ == 0)
{
lean_dec(v_discr_3644_);
lean_dec_ref_known(v_code_3431_, 1);
goto v___jp_3661_;
}
else
{
uint8_t v___x_3677_; 
v___x_3677_ = l_Lean_instBEqFVarId_beq(v_discr_3644_, v_fvarId_3651_);
lean_dec(v_discr_3644_);
if (v___x_3677_ == 0)
{
lean_dec_ref_known(v_code_3431_, 1);
goto v___jp_3661_;
}
else
{
lean_object* v___x_3678_; 
lean_del_object(v___x_3659_);
lean_dec(v_a_3657_);
lean_del_object(v___x_3653_);
lean_dec(v_fvarId_3651_);
lean_dec_ref(v___x_3649_);
lean_del_object(v___x_3647_);
lean_dec(v_typeName_3642_);
v___x_3678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3678_, 0, v_code_3431_);
return v___x_3678_;
}
}
}
v___jp_3661_:
{
lean_object* v___x_3663_; 
if (v_isShared_3648_ == 0)
{
lean_ctor_set(v___x_3647_, 3, v_a_3657_);
lean_ctor_set(v___x_3647_, 2, v_fvarId_3651_);
lean_ctor_set(v___x_3647_, 1, v___x_3649_);
v___x_3663_ = v___x_3647_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3670_; 
v_reuseFailAlloc_3670_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3670_, 0, v_typeName_3642_);
lean_ctor_set(v_reuseFailAlloc_3670_, 1, v___x_3649_);
lean_ctor_set(v_reuseFailAlloc_3670_, 2, v_fvarId_3651_);
lean_ctor_set(v_reuseFailAlloc_3670_, 3, v_a_3657_);
v___x_3663_ = v_reuseFailAlloc_3670_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
lean_object* v___x_3665_; 
if (v_isShared_3654_ == 0)
{
lean_ctor_set_tag(v___x_3653_, 4);
lean_ctor_set(v___x_3653_, 0, v___x_3663_);
v___x_3665_ = v___x_3653_;
goto v_reusejp_3664_;
}
else
{
lean_object* v_reuseFailAlloc_3669_; 
v_reuseFailAlloc_3669_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3669_, 0, v___x_3663_);
v___x_3665_ = v_reuseFailAlloc_3669_;
goto v_reusejp_3664_;
}
v_reusejp_3664_:
{
lean_object* v___x_3667_; 
if (v_isShared_3660_ == 0)
{
lean_ctor_set(v___x_3659_, 0, v___x_3665_);
v___x_3667_ = v___x_3659_;
goto v_reusejp_3666_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v___x_3665_);
v___x_3667_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3666_;
}
v_reusejp_3666_:
{
return v___x_3667_;
}
}
}
}
}
}
else
{
lean_object* v_a_3680_; lean_object* v___x_3682_; uint8_t v_isShared_3683_; uint8_t v_isSharedCheck_3687_; 
lean_del_object(v___x_3653_);
lean_dec(v_fvarId_3651_);
lean_dec_ref(v___x_3649_);
lean_del_object(v___x_3647_);
lean_dec_ref(v_alts_3645_);
lean_dec(v_discr_3644_);
lean_dec_ref(v_resultType_3643_);
lean_dec(v_typeName_3642_);
lean_dec_ref_known(v_code_3431_, 1);
v_a_3680_ = lean_ctor_get(v___x_3656_, 0);
v_isSharedCheck_3687_ = !lean_is_exclusive(v___x_3656_);
if (v_isSharedCheck_3687_ == 0)
{
v___x_3682_ = v___x_3656_;
v_isShared_3683_ = v_isSharedCheck_3687_;
goto v_resetjp_3681_;
}
else
{
lean_inc(v_a_3680_);
lean_dec(v___x_3656_);
v___x_3682_ = lean_box(0);
v_isShared_3683_ = v_isSharedCheck_3687_;
goto v_resetjp_3681_;
}
v_resetjp_3681_:
{
lean_object* v___x_3685_; 
if (v_isShared_3683_ == 0)
{
v___x_3685_ = v___x_3682_;
goto v_reusejp_3684_;
}
else
{
lean_object* v_reuseFailAlloc_3686_; 
v_reuseFailAlloc_3686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3686_, 0, v_a_3680_);
v___x_3685_ = v_reuseFailAlloc_3686_;
goto v_reusejp_3684_;
}
v_reusejp_3684_:
{
return v___x_3685_;
}
}
}
}
}
else
{
lean_object* v___x_3689_; 
lean_dec_ref(v___x_3649_);
lean_del_object(v___x_3647_);
lean_dec_ref(v_alts_3645_);
lean_dec(v_discr_3644_);
lean_dec_ref(v_resultType_3643_);
lean_dec(v_typeName_3642_);
lean_dec_ref_known(v_code_3431_, 1);
v___x_3689_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_3689_;
}
}
}
case 5:
{
lean_object* v_fvarId_3691_; lean_object* v___x_3692_; 
v_fvarId_3691_ = lean_ctor_get(v_code_3431_, 0);
lean_inc(v_fvarId_3691_);
v___x_3692_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_fvarId_3691_, v_t_3430_);
if (lean_obj_tag(v___x_3692_) == 0)
{
lean_object* v_fvarId_3693_; lean_object* v___x_3695_; uint8_t v_isShared_3696_; uint8_t v_isSharedCheck_3712_; 
v_fvarId_3693_ = lean_ctor_get(v___x_3692_, 0);
v_isSharedCheck_3712_ = !lean_is_exclusive(v___x_3692_);
if (v_isSharedCheck_3712_ == 0)
{
v___x_3695_ = v___x_3692_;
v_isShared_3696_ = v_isSharedCheck_3712_;
goto v_resetjp_3694_;
}
else
{
lean_inc(v_fvarId_3693_);
lean_dec(v___x_3692_);
v___x_3695_ = lean_box(0);
v_isShared_3696_ = v_isSharedCheck_3712_;
goto v_resetjp_3694_;
}
v_resetjp_3694_:
{
uint8_t v___x_3697_; 
v___x_3697_ = l_Lean_instBEqFVarId_beq(v_fvarId_3691_, v_fvarId_3693_);
if (v___x_3697_ == 0)
{
lean_object* v___x_3699_; uint8_t v_isShared_3700_; uint8_t v_isSharedCheck_3707_; 
v_isSharedCheck_3707_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3707_ == 0)
{
lean_object* v_unused_3708_; 
v_unused_3708_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3708_);
v___x_3699_ = v_code_3431_;
v_isShared_3700_ = v_isSharedCheck_3707_;
goto v_resetjp_3698_;
}
else
{
lean_dec(v_code_3431_);
v___x_3699_ = lean_box(0);
v_isShared_3700_ = v_isSharedCheck_3707_;
goto v_resetjp_3698_;
}
v_resetjp_3698_:
{
lean_object* v___x_3702_; 
if (v_isShared_3700_ == 0)
{
lean_ctor_set(v___x_3699_, 0, v_fvarId_3693_);
v___x_3702_ = v___x_3699_;
goto v_reusejp_3701_;
}
else
{
lean_object* v_reuseFailAlloc_3706_; 
v_reuseFailAlloc_3706_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3706_, 0, v_fvarId_3693_);
v___x_3702_ = v_reuseFailAlloc_3706_;
goto v_reusejp_3701_;
}
v_reusejp_3701_:
{
lean_object* v___x_3704_; 
if (v_isShared_3696_ == 0)
{
lean_ctor_set(v___x_3695_, 0, v___x_3702_);
v___x_3704_ = v___x_3695_;
goto v_reusejp_3703_;
}
else
{
lean_object* v_reuseFailAlloc_3705_; 
v_reuseFailAlloc_3705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3705_, 0, v___x_3702_);
v___x_3704_ = v_reuseFailAlloc_3705_;
goto v_reusejp_3703_;
}
v_reusejp_3703_:
{
return v___x_3704_;
}
}
}
}
else
{
lean_object* v___x_3710_; 
lean_dec(v_fvarId_3693_);
if (v_isShared_3696_ == 0)
{
lean_ctor_set(v___x_3695_, 0, v_code_3431_);
v___x_3710_ = v___x_3695_;
goto v_reusejp_3709_;
}
else
{
lean_object* v_reuseFailAlloc_3711_; 
v_reuseFailAlloc_3711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3711_, 0, v_code_3431_);
v___x_3710_ = v_reuseFailAlloc_3711_;
goto v_reusejp_3709_;
}
v_reusejp_3709_:
{
return v___x_3710_;
}
}
}
}
else
{
lean_object* v___x_3713_; 
lean_dec_ref_known(v_code_3431_, 1);
v___x_3713_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_3713_;
}
}
case 6:
{
lean_object* v_type_3714_; lean_object* v___x_3715_; size_t v___x_3716_; size_t v___x_3717_; uint8_t v___x_3718_; 
v_type_3714_ = lean_ctor_get(v_code_3431_, 0);
lean_inc_ref(v_type_3714_);
v___x_3715_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3429_, v_a_3432_, v_t_3430_, v_type_3714_);
v___x_3716_ = lean_ptr_addr(v_type_3714_);
v___x_3717_ = lean_ptr_addr(v___x_3715_);
v___x_3718_ = lean_usize_dec_eq(v___x_3716_, v___x_3717_);
if (v___x_3718_ == 0)
{
lean_object* v___x_3720_; uint8_t v_isShared_3721_; uint8_t v_isSharedCheck_3726_; 
v_isSharedCheck_3726_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3726_ == 0)
{
lean_object* v_unused_3727_; 
v_unused_3727_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3727_);
v___x_3720_ = v_code_3431_;
v_isShared_3721_ = v_isSharedCheck_3726_;
goto v_resetjp_3719_;
}
else
{
lean_dec(v_code_3431_);
v___x_3720_ = lean_box(0);
v_isShared_3721_ = v_isSharedCheck_3726_;
goto v_resetjp_3719_;
}
v_resetjp_3719_:
{
lean_object* v___x_3723_; 
if (v_isShared_3721_ == 0)
{
lean_ctor_set(v___x_3720_, 0, v___x_3715_);
v___x_3723_ = v___x_3720_;
goto v_reusejp_3722_;
}
else
{
lean_object* v_reuseFailAlloc_3725_; 
v_reuseFailAlloc_3725_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3725_, 0, v___x_3715_);
v___x_3723_ = v_reuseFailAlloc_3725_;
goto v_reusejp_3722_;
}
v_reusejp_3722_:
{
lean_object* v___x_3724_; 
v___x_3724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3724_, 0, v___x_3723_);
return v___x_3724_;
}
}
}
else
{
lean_object* v___x_3728_; 
lean_dec_ref(v___x_3715_);
v___x_3728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3728_, 0, v_code_3431_);
return v___x_3728_;
}
}
case 7:
{
lean_object* v_fvarId_3729_; lean_object* v_i_3730_; lean_object* v_y_3731_; lean_object* v_k_3732_; lean_object* v___x_3733_; 
v_fvarId_3729_ = lean_ctor_get(v_code_3431_, 0);
v_i_3730_ = lean_ctor_get(v_code_3431_, 1);
v_y_3731_ = lean_ctor_get(v_code_3431_, 2);
v_k_3732_ = lean_ctor_get(v_code_3431_, 3);
lean_inc(v_fvarId_3729_);
v___x_3733_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_fvarId_3729_, v_t_3430_);
if (lean_obj_tag(v___x_3733_) == 0)
{
lean_object* v_fvarId_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; 
v_fvarId_3734_ = lean_ctor_get(v___x_3733_, 0);
lean_inc(v_fvarId_3734_);
lean_dec_ref_known(v___x_3733_, 1);
lean_inc(v_y_3731_);
v___x_3735_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_3429_, v_a_3432_, v_y_3731_, v_t_3430_);
lean_inc_ref(v_k_3732_);
v___x_3736_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_3732_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_3736_) == 0)
{
lean_object* v_a_3737_; lean_object* v___x_3739_; uint8_t v_isShared_3740_; uint8_t v_isSharedCheck_3810_; 
v_a_3737_ = lean_ctor_get(v___x_3736_, 0);
v_isSharedCheck_3810_ = !lean_is_exclusive(v___x_3736_);
if (v_isSharedCheck_3810_ == 0)
{
v___x_3739_ = v___x_3736_;
v_isShared_3740_ = v_isSharedCheck_3810_;
goto v_resetjp_3738_;
}
else
{
lean_inc(v_a_3737_);
lean_dec(v___x_3736_);
v___x_3739_ = lean_box(0);
v_isShared_3740_ = v_isSharedCheck_3810_;
goto v_resetjp_3738_;
}
v_resetjp_3738_:
{
size_t v___x_3741_; size_t v___x_3742_; uint8_t v___x_3743_; 
v___x_3741_ = lean_ptr_addr(v_fvarId_3729_);
v___x_3742_ = lean_ptr_addr(v_fvarId_3734_);
v___x_3743_ = lean_usize_dec_eq(v___x_3741_, v___x_3742_);
if (v___x_3743_ == 0)
{
lean_object* v___x_3745_; uint8_t v_isShared_3746_; uint8_t v_isSharedCheck_3753_; 
lean_inc(v_i_3730_);
v_isSharedCheck_3753_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3753_ == 0)
{
lean_object* v_unused_3754_; lean_object* v_unused_3755_; lean_object* v_unused_3756_; lean_object* v_unused_3757_; 
v_unused_3754_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3754_);
v_unused_3755_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3755_);
v_unused_3756_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3756_);
v_unused_3757_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3757_);
v___x_3745_ = v_code_3431_;
v_isShared_3746_ = v_isSharedCheck_3753_;
goto v_resetjp_3744_;
}
else
{
lean_dec(v_code_3431_);
v___x_3745_ = lean_box(0);
v_isShared_3746_ = v_isSharedCheck_3753_;
goto v_resetjp_3744_;
}
v_resetjp_3744_:
{
lean_object* v___x_3748_; 
if (v_isShared_3746_ == 0)
{
lean_ctor_set(v___x_3745_, 3, v_a_3737_);
lean_ctor_set(v___x_3745_, 2, v___x_3735_);
lean_ctor_set(v___x_3745_, 0, v_fvarId_3734_);
v___x_3748_ = v___x_3745_;
goto v_reusejp_3747_;
}
else
{
lean_object* v_reuseFailAlloc_3752_; 
v_reuseFailAlloc_3752_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3752_, 0, v_fvarId_3734_);
lean_ctor_set(v_reuseFailAlloc_3752_, 1, v_i_3730_);
lean_ctor_set(v_reuseFailAlloc_3752_, 2, v___x_3735_);
lean_ctor_set(v_reuseFailAlloc_3752_, 3, v_a_3737_);
v___x_3748_ = v_reuseFailAlloc_3752_;
goto v_reusejp_3747_;
}
v_reusejp_3747_:
{
lean_object* v___x_3750_; 
if (v_isShared_3740_ == 0)
{
lean_ctor_set(v___x_3739_, 0, v___x_3748_);
v___x_3750_ = v___x_3739_;
goto v_reusejp_3749_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v___x_3748_);
v___x_3750_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3749_;
}
v_reusejp_3749_:
{
return v___x_3750_;
}
}
}
}
else
{
uint8_t v___x_3758_; 
v___x_3758_ = lean_nat_dec_eq(v_i_3730_, v_i_3730_);
if (v___x_3758_ == 0)
{
lean_object* v___x_3760_; uint8_t v_isShared_3761_; uint8_t v_isSharedCheck_3768_; 
lean_inc(v_i_3730_);
v_isSharedCheck_3768_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3768_ == 0)
{
lean_object* v_unused_3769_; lean_object* v_unused_3770_; lean_object* v_unused_3771_; lean_object* v_unused_3772_; 
v_unused_3769_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3769_);
v_unused_3770_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3770_);
v_unused_3771_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3771_);
v_unused_3772_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3772_);
v___x_3760_ = v_code_3431_;
v_isShared_3761_ = v_isSharedCheck_3768_;
goto v_resetjp_3759_;
}
else
{
lean_dec(v_code_3431_);
v___x_3760_ = lean_box(0);
v_isShared_3761_ = v_isSharedCheck_3768_;
goto v_resetjp_3759_;
}
v_resetjp_3759_:
{
lean_object* v___x_3763_; 
if (v_isShared_3761_ == 0)
{
lean_ctor_set(v___x_3760_, 3, v_a_3737_);
lean_ctor_set(v___x_3760_, 2, v___x_3735_);
lean_ctor_set(v___x_3760_, 0, v_fvarId_3734_);
v___x_3763_ = v___x_3760_;
goto v_reusejp_3762_;
}
else
{
lean_object* v_reuseFailAlloc_3767_; 
v_reuseFailAlloc_3767_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3767_, 0, v_fvarId_3734_);
lean_ctor_set(v_reuseFailAlloc_3767_, 1, v_i_3730_);
lean_ctor_set(v_reuseFailAlloc_3767_, 2, v___x_3735_);
lean_ctor_set(v_reuseFailAlloc_3767_, 3, v_a_3737_);
v___x_3763_ = v_reuseFailAlloc_3767_;
goto v_reusejp_3762_;
}
v_reusejp_3762_:
{
lean_object* v___x_3765_; 
if (v_isShared_3740_ == 0)
{
lean_ctor_set(v___x_3739_, 0, v___x_3763_);
v___x_3765_ = v___x_3739_;
goto v_reusejp_3764_;
}
else
{
lean_object* v_reuseFailAlloc_3766_; 
v_reuseFailAlloc_3766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3766_, 0, v___x_3763_);
v___x_3765_ = v_reuseFailAlloc_3766_;
goto v_reusejp_3764_;
}
v_reusejp_3764_:
{
return v___x_3765_;
}
}
}
}
else
{
size_t v___x_3773_; size_t v___x_3774_; uint8_t v___x_3775_; 
v___x_3773_ = lean_ptr_addr(v_y_3731_);
v___x_3774_ = lean_ptr_addr(v___x_3735_);
v___x_3775_ = lean_usize_dec_eq(v___x_3773_, v___x_3774_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3777_; uint8_t v_isShared_3778_; uint8_t v_isSharedCheck_3785_; 
lean_inc(v_i_3730_);
v_isSharedCheck_3785_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3785_ == 0)
{
lean_object* v_unused_3786_; lean_object* v_unused_3787_; lean_object* v_unused_3788_; lean_object* v_unused_3789_; 
v_unused_3786_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3786_);
v_unused_3787_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3787_);
v_unused_3788_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3788_);
v_unused_3789_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3789_);
v___x_3777_ = v_code_3431_;
v_isShared_3778_ = v_isSharedCheck_3785_;
goto v_resetjp_3776_;
}
else
{
lean_dec(v_code_3431_);
v___x_3777_ = lean_box(0);
v_isShared_3778_ = v_isSharedCheck_3785_;
goto v_resetjp_3776_;
}
v_resetjp_3776_:
{
lean_object* v___x_3780_; 
if (v_isShared_3778_ == 0)
{
lean_ctor_set(v___x_3777_, 3, v_a_3737_);
lean_ctor_set(v___x_3777_, 2, v___x_3735_);
lean_ctor_set(v___x_3777_, 0, v_fvarId_3734_);
v___x_3780_ = v___x_3777_;
goto v_reusejp_3779_;
}
else
{
lean_object* v_reuseFailAlloc_3784_; 
v_reuseFailAlloc_3784_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3784_, 0, v_fvarId_3734_);
lean_ctor_set(v_reuseFailAlloc_3784_, 1, v_i_3730_);
lean_ctor_set(v_reuseFailAlloc_3784_, 2, v___x_3735_);
lean_ctor_set(v_reuseFailAlloc_3784_, 3, v_a_3737_);
v___x_3780_ = v_reuseFailAlloc_3784_;
goto v_reusejp_3779_;
}
v_reusejp_3779_:
{
lean_object* v___x_3782_; 
if (v_isShared_3740_ == 0)
{
lean_ctor_set(v___x_3739_, 0, v___x_3780_);
v___x_3782_ = v___x_3739_;
goto v_reusejp_3781_;
}
else
{
lean_object* v_reuseFailAlloc_3783_; 
v_reuseFailAlloc_3783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3783_, 0, v___x_3780_);
v___x_3782_ = v_reuseFailAlloc_3783_;
goto v_reusejp_3781_;
}
v_reusejp_3781_:
{
return v___x_3782_;
}
}
}
}
else
{
size_t v___x_3790_; size_t v___x_3791_; uint8_t v___x_3792_; 
v___x_3790_ = lean_ptr_addr(v_k_3732_);
v___x_3791_ = lean_ptr_addr(v_a_3737_);
v___x_3792_ = lean_usize_dec_eq(v___x_3790_, v___x_3791_);
if (v___x_3792_ == 0)
{
lean_object* v___x_3794_; uint8_t v_isShared_3795_; uint8_t v_isSharedCheck_3802_; 
lean_inc(v_i_3730_);
v_isSharedCheck_3802_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3802_ == 0)
{
lean_object* v_unused_3803_; lean_object* v_unused_3804_; lean_object* v_unused_3805_; lean_object* v_unused_3806_; 
v_unused_3803_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3803_);
v_unused_3804_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3804_);
v_unused_3805_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3805_);
v_unused_3806_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3806_);
v___x_3794_ = v_code_3431_;
v_isShared_3795_ = v_isSharedCheck_3802_;
goto v_resetjp_3793_;
}
else
{
lean_dec(v_code_3431_);
v___x_3794_ = lean_box(0);
v_isShared_3795_ = v_isSharedCheck_3802_;
goto v_resetjp_3793_;
}
v_resetjp_3793_:
{
lean_object* v___x_3797_; 
if (v_isShared_3795_ == 0)
{
lean_ctor_set(v___x_3794_, 3, v_a_3737_);
lean_ctor_set(v___x_3794_, 2, v___x_3735_);
lean_ctor_set(v___x_3794_, 0, v_fvarId_3734_);
v___x_3797_ = v___x_3794_;
goto v_reusejp_3796_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v_fvarId_3734_);
lean_ctor_set(v_reuseFailAlloc_3801_, 1, v_i_3730_);
lean_ctor_set(v_reuseFailAlloc_3801_, 2, v___x_3735_);
lean_ctor_set(v_reuseFailAlloc_3801_, 3, v_a_3737_);
v___x_3797_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3796_;
}
v_reusejp_3796_:
{
lean_object* v___x_3799_; 
if (v_isShared_3740_ == 0)
{
lean_ctor_set(v___x_3739_, 0, v___x_3797_);
v___x_3799_ = v___x_3739_;
goto v_reusejp_3798_;
}
else
{
lean_object* v_reuseFailAlloc_3800_; 
v_reuseFailAlloc_3800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3800_, 0, v___x_3797_);
v___x_3799_ = v_reuseFailAlloc_3800_;
goto v_reusejp_3798_;
}
v_reusejp_3798_:
{
return v___x_3799_;
}
}
}
}
else
{
lean_object* v___x_3808_; 
lean_dec(v_a_3737_);
lean_dec(v___x_3735_);
lean_dec(v_fvarId_3734_);
if (v_isShared_3740_ == 0)
{
lean_ctor_set(v___x_3739_, 0, v_code_3431_);
v___x_3808_ = v___x_3739_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3809_; 
v_reuseFailAlloc_3809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3809_, 0, v_code_3431_);
v___x_3808_ = v_reuseFailAlloc_3809_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
return v___x_3808_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_3735_);
lean_dec(v_fvarId_3734_);
lean_dec_ref_known(v_code_3431_, 4);
return v___x_3736_;
}
}
else
{
lean_object* v___x_3811_; 
lean_dec_ref_known(v_code_3431_, 4);
v___x_3811_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_3811_;
}
}
case 8:
{
lean_object* v_fvarId_3812_; lean_object* v_i_3813_; lean_object* v_y_3814_; lean_object* v_k_3815_; lean_object* v___x_3816_; 
v_fvarId_3812_ = lean_ctor_get(v_code_3431_, 0);
v_i_3813_ = lean_ctor_get(v_code_3431_, 1);
v_y_3814_ = lean_ctor_get(v_code_3431_, 2);
v_k_3815_ = lean_ctor_get(v_code_3431_, 3);
lean_inc(v_fvarId_3812_);
v___x_3816_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_fvarId_3812_, v_t_3430_);
if (lean_obj_tag(v___x_3816_) == 0)
{
lean_object* v_fvarId_3817_; lean_object* v___x_3818_; 
v_fvarId_3817_ = lean_ctor_get(v___x_3816_, 0);
lean_inc(v_fvarId_3817_);
lean_dec_ref_known(v___x_3816_, 1);
lean_inc(v_y_3814_);
v___x_3818_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_y_3814_, v_t_3430_);
if (lean_obj_tag(v___x_3818_) == 0)
{
lean_object* v_fvarId_3819_; lean_object* v___x_3820_; 
v_fvarId_3819_ = lean_ctor_get(v___x_3818_, 0);
lean_inc(v_fvarId_3819_);
lean_dec_ref_known(v___x_3818_, 1);
lean_inc_ref(v_k_3815_);
v___x_3820_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_3815_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_3820_) == 0)
{
lean_object* v_a_3821_; lean_object* v___x_3823_; uint8_t v_isShared_3824_; uint8_t v_isSharedCheck_3894_; 
v_a_3821_ = lean_ctor_get(v___x_3820_, 0);
v_isSharedCheck_3894_ = !lean_is_exclusive(v___x_3820_);
if (v_isSharedCheck_3894_ == 0)
{
v___x_3823_ = v___x_3820_;
v_isShared_3824_ = v_isSharedCheck_3894_;
goto v_resetjp_3822_;
}
else
{
lean_inc(v_a_3821_);
lean_dec(v___x_3820_);
v___x_3823_ = lean_box(0);
v_isShared_3824_ = v_isSharedCheck_3894_;
goto v_resetjp_3822_;
}
v_resetjp_3822_:
{
size_t v___x_3825_; size_t v___x_3826_; uint8_t v___x_3827_; 
v___x_3825_ = lean_ptr_addr(v_fvarId_3812_);
v___x_3826_ = lean_ptr_addr(v_fvarId_3817_);
v___x_3827_ = lean_usize_dec_eq(v___x_3825_, v___x_3826_);
if (v___x_3827_ == 0)
{
lean_object* v___x_3829_; uint8_t v_isShared_3830_; uint8_t v_isSharedCheck_3837_; 
lean_inc(v_i_3813_);
v_isSharedCheck_3837_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3837_ == 0)
{
lean_object* v_unused_3838_; lean_object* v_unused_3839_; lean_object* v_unused_3840_; lean_object* v_unused_3841_; 
v_unused_3838_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3838_);
v_unused_3839_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3839_);
v_unused_3840_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3840_);
v_unused_3841_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3841_);
v___x_3829_ = v_code_3431_;
v_isShared_3830_ = v_isSharedCheck_3837_;
goto v_resetjp_3828_;
}
else
{
lean_dec(v_code_3431_);
v___x_3829_ = lean_box(0);
v_isShared_3830_ = v_isSharedCheck_3837_;
goto v_resetjp_3828_;
}
v_resetjp_3828_:
{
lean_object* v___x_3832_; 
if (v_isShared_3830_ == 0)
{
lean_ctor_set(v___x_3829_, 3, v_a_3821_);
lean_ctor_set(v___x_3829_, 2, v_fvarId_3819_);
lean_ctor_set(v___x_3829_, 0, v_fvarId_3817_);
v___x_3832_ = v___x_3829_;
goto v_reusejp_3831_;
}
else
{
lean_object* v_reuseFailAlloc_3836_; 
v_reuseFailAlloc_3836_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3836_, 0, v_fvarId_3817_);
lean_ctor_set(v_reuseFailAlloc_3836_, 1, v_i_3813_);
lean_ctor_set(v_reuseFailAlloc_3836_, 2, v_fvarId_3819_);
lean_ctor_set(v_reuseFailAlloc_3836_, 3, v_a_3821_);
v___x_3832_ = v_reuseFailAlloc_3836_;
goto v_reusejp_3831_;
}
v_reusejp_3831_:
{
lean_object* v___x_3834_; 
if (v_isShared_3824_ == 0)
{
lean_ctor_set(v___x_3823_, 0, v___x_3832_);
v___x_3834_ = v___x_3823_;
goto v_reusejp_3833_;
}
else
{
lean_object* v_reuseFailAlloc_3835_; 
v_reuseFailAlloc_3835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3835_, 0, v___x_3832_);
v___x_3834_ = v_reuseFailAlloc_3835_;
goto v_reusejp_3833_;
}
v_reusejp_3833_:
{
return v___x_3834_;
}
}
}
}
else
{
uint8_t v___x_3842_; 
v___x_3842_ = lean_nat_dec_eq(v_i_3813_, v_i_3813_);
if (v___x_3842_ == 0)
{
lean_object* v___x_3844_; uint8_t v_isShared_3845_; uint8_t v_isSharedCheck_3852_; 
lean_inc(v_i_3813_);
v_isSharedCheck_3852_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3852_ == 0)
{
lean_object* v_unused_3853_; lean_object* v_unused_3854_; lean_object* v_unused_3855_; lean_object* v_unused_3856_; 
v_unused_3853_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3853_);
v_unused_3854_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3854_);
v_unused_3855_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3855_);
v_unused_3856_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3856_);
v___x_3844_ = v_code_3431_;
v_isShared_3845_ = v_isSharedCheck_3852_;
goto v_resetjp_3843_;
}
else
{
lean_dec(v_code_3431_);
v___x_3844_ = lean_box(0);
v_isShared_3845_ = v_isSharedCheck_3852_;
goto v_resetjp_3843_;
}
v_resetjp_3843_:
{
lean_object* v___x_3847_; 
if (v_isShared_3845_ == 0)
{
lean_ctor_set(v___x_3844_, 3, v_a_3821_);
lean_ctor_set(v___x_3844_, 2, v_fvarId_3819_);
lean_ctor_set(v___x_3844_, 0, v_fvarId_3817_);
v___x_3847_ = v___x_3844_;
goto v_reusejp_3846_;
}
else
{
lean_object* v_reuseFailAlloc_3851_; 
v_reuseFailAlloc_3851_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3851_, 0, v_fvarId_3817_);
lean_ctor_set(v_reuseFailAlloc_3851_, 1, v_i_3813_);
lean_ctor_set(v_reuseFailAlloc_3851_, 2, v_fvarId_3819_);
lean_ctor_set(v_reuseFailAlloc_3851_, 3, v_a_3821_);
v___x_3847_ = v_reuseFailAlloc_3851_;
goto v_reusejp_3846_;
}
v_reusejp_3846_:
{
lean_object* v___x_3849_; 
if (v_isShared_3824_ == 0)
{
lean_ctor_set(v___x_3823_, 0, v___x_3847_);
v___x_3849_ = v___x_3823_;
goto v_reusejp_3848_;
}
else
{
lean_object* v_reuseFailAlloc_3850_; 
v_reuseFailAlloc_3850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3850_, 0, v___x_3847_);
v___x_3849_ = v_reuseFailAlloc_3850_;
goto v_reusejp_3848_;
}
v_reusejp_3848_:
{
return v___x_3849_;
}
}
}
}
else
{
size_t v___x_3857_; size_t v___x_3858_; uint8_t v___x_3859_; 
v___x_3857_ = lean_ptr_addr(v_y_3814_);
v___x_3858_ = lean_ptr_addr(v_fvarId_3819_);
v___x_3859_ = lean_usize_dec_eq(v___x_3857_, v___x_3858_);
if (v___x_3859_ == 0)
{
lean_object* v___x_3861_; uint8_t v_isShared_3862_; uint8_t v_isSharedCheck_3869_; 
lean_inc(v_i_3813_);
v_isSharedCheck_3869_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3869_ == 0)
{
lean_object* v_unused_3870_; lean_object* v_unused_3871_; lean_object* v_unused_3872_; lean_object* v_unused_3873_; 
v_unused_3870_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3870_);
v_unused_3871_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3871_);
v_unused_3872_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3872_);
v_unused_3873_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3873_);
v___x_3861_ = v_code_3431_;
v_isShared_3862_ = v_isSharedCheck_3869_;
goto v_resetjp_3860_;
}
else
{
lean_dec(v_code_3431_);
v___x_3861_ = lean_box(0);
v_isShared_3862_ = v_isSharedCheck_3869_;
goto v_resetjp_3860_;
}
v_resetjp_3860_:
{
lean_object* v___x_3864_; 
if (v_isShared_3862_ == 0)
{
lean_ctor_set(v___x_3861_, 3, v_a_3821_);
lean_ctor_set(v___x_3861_, 2, v_fvarId_3819_);
lean_ctor_set(v___x_3861_, 0, v_fvarId_3817_);
v___x_3864_ = v___x_3861_;
goto v_reusejp_3863_;
}
else
{
lean_object* v_reuseFailAlloc_3868_; 
v_reuseFailAlloc_3868_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3868_, 0, v_fvarId_3817_);
lean_ctor_set(v_reuseFailAlloc_3868_, 1, v_i_3813_);
lean_ctor_set(v_reuseFailAlloc_3868_, 2, v_fvarId_3819_);
lean_ctor_set(v_reuseFailAlloc_3868_, 3, v_a_3821_);
v___x_3864_ = v_reuseFailAlloc_3868_;
goto v_reusejp_3863_;
}
v_reusejp_3863_:
{
lean_object* v___x_3866_; 
if (v_isShared_3824_ == 0)
{
lean_ctor_set(v___x_3823_, 0, v___x_3864_);
v___x_3866_ = v___x_3823_;
goto v_reusejp_3865_;
}
else
{
lean_object* v_reuseFailAlloc_3867_; 
v_reuseFailAlloc_3867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3867_, 0, v___x_3864_);
v___x_3866_ = v_reuseFailAlloc_3867_;
goto v_reusejp_3865_;
}
v_reusejp_3865_:
{
return v___x_3866_;
}
}
}
}
else
{
size_t v___x_3874_; size_t v___x_3875_; uint8_t v___x_3876_; 
v___x_3874_ = lean_ptr_addr(v_k_3815_);
v___x_3875_ = lean_ptr_addr(v_a_3821_);
v___x_3876_ = lean_usize_dec_eq(v___x_3874_, v___x_3875_);
if (v___x_3876_ == 0)
{
lean_object* v___x_3878_; uint8_t v_isShared_3879_; uint8_t v_isSharedCheck_3886_; 
lean_inc(v_i_3813_);
v_isSharedCheck_3886_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3886_ == 0)
{
lean_object* v_unused_3887_; lean_object* v_unused_3888_; lean_object* v_unused_3889_; lean_object* v_unused_3890_; 
v_unused_3887_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3887_);
v_unused_3888_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3888_);
v_unused_3889_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3889_);
v_unused_3890_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3890_);
v___x_3878_ = v_code_3431_;
v_isShared_3879_ = v_isSharedCheck_3886_;
goto v_resetjp_3877_;
}
else
{
lean_dec(v_code_3431_);
v___x_3878_ = lean_box(0);
v_isShared_3879_ = v_isSharedCheck_3886_;
goto v_resetjp_3877_;
}
v_resetjp_3877_:
{
lean_object* v___x_3881_; 
if (v_isShared_3879_ == 0)
{
lean_ctor_set(v___x_3878_, 3, v_a_3821_);
lean_ctor_set(v___x_3878_, 2, v_fvarId_3819_);
lean_ctor_set(v___x_3878_, 0, v_fvarId_3817_);
v___x_3881_ = v___x_3878_;
goto v_reusejp_3880_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v_fvarId_3817_);
lean_ctor_set(v_reuseFailAlloc_3885_, 1, v_i_3813_);
lean_ctor_set(v_reuseFailAlloc_3885_, 2, v_fvarId_3819_);
lean_ctor_set(v_reuseFailAlloc_3885_, 3, v_a_3821_);
v___x_3881_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3880_;
}
v_reusejp_3880_:
{
lean_object* v___x_3883_; 
if (v_isShared_3824_ == 0)
{
lean_ctor_set(v___x_3823_, 0, v___x_3881_);
v___x_3883_ = v___x_3823_;
goto v_reusejp_3882_;
}
else
{
lean_object* v_reuseFailAlloc_3884_; 
v_reuseFailAlloc_3884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3884_, 0, v___x_3881_);
v___x_3883_ = v_reuseFailAlloc_3884_;
goto v_reusejp_3882_;
}
v_reusejp_3882_:
{
return v___x_3883_;
}
}
}
}
else
{
lean_object* v___x_3892_; 
lean_dec(v_a_3821_);
lean_dec(v_fvarId_3819_);
lean_dec(v_fvarId_3817_);
if (v_isShared_3824_ == 0)
{
lean_ctor_set(v___x_3823_, 0, v_code_3431_);
v___x_3892_ = v___x_3823_;
goto v_reusejp_3891_;
}
else
{
lean_object* v_reuseFailAlloc_3893_; 
v_reuseFailAlloc_3893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3893_, 0, v_code_3431_);
v___x_3892_ = v_reuseFailAlloc_3893_;
goto v_reusejp_3891_;
}
v_reusejp_3891_:
{
return v___x_3892_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fvarId_3819_);
lean_dec(v_fvarId_3817_);
lean_dec_ref_known(v_code_3431_, 4);
return v___x_3820_;
}
}
else
{
lean_object* v___x_3895_; 
lean_dec(v_fvarId_3817_);
lean_dec_ref_known(v_code_3431_, 4);
v___x_3895_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_3895_;
}
}
else
{
lean_object* v___x_3896_; 
lean_dec_ref_known(v_code_3431_, 4);
v___x_3896_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_3896_;
}
}
case 9:
{
lean_object* v_fvarId_3897_; lean_object* v_i_3898_; lean_object* v_offset_3899_; lean_object* v_y_3900_; lean_object* v_ty_3901_; lean_object* v_k_3902_; lean_object* v___x_3903_; 
v_fvarId_3897_ = lean_ctor_get(v_code_3431_, 0);
v_i_3898_ = lean_ctor_get(v_code_3431_, 1);
v_offset_3899_ = lean_ctor_get(v_code_3431_, 2);
v_y_3900_ = lean_ctor_get(v_code_3431_, 3);
v_ty_3901_ = lean_ctor_get(v_code_3431_, 4);
v_k_3902_ = lean_ctor_get(v_code_3431_, 5);
lean_inc(v_fvarId_3897_);
v___x_3903_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_fvarId_3897_, v_t_3430_);
if (lean_obj_tag(v___x_3903_) == 0)
{
lean_object* v_fvarId_3904_; lean_object* v___x_3905_; 
v_fvarId_3904_ = lean_ctor_get(v___x_3903_, 0);
lean_inc(v_fvarId_3904_);
lean_dec_ref_known(v___x_3903_, 1);
lean_inc(v_y_3900_);
v___x_3905_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_y_3900_, v_t_3430_);
if (lean_obj_tag(v___x_3905_) == 0)
{
lean_object* v_fvarId_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; 
v_fvarId_3906_ = lean_ctor_get(v___x_3905_, 0);
lean_inc(v_fvarId_3906_);
lean_dec_ref_known(v___x_3905_, 1);
lean_inc_ref(v_ty_3901_);
v___x_3907_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3429_, v_a_3432_, v_t_3430_, v_ty_3901_);
lean_inc_ref(v_k_3902_);
v___x_3908_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_3902_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_3908_) == 0)
{
lean_object* v_a_3909_; lean_object* v___x_3911_; uint8_t v_isShared_3912_; uint8_t v_isSharedCheck_4026_; 
v_a_3909_ = lean_ctor_get(v___x_3908_, 0);
v_isSharedCheck_4026_ = !lean_is_exclusive(v___x_3908_);
if (v_isSharedCheck_4026_ == 0)
{
v___x_3911_ = v___x_3908_;
v_isShared_3912_ = v_isSharedCheck_4026_;
goto v_resetjp_3910_;
}
else
{
lean_inc(v_a_3909_);
lean_dec(v___x_3908_);
v___x_3911_ = lean_box(0);
v_isShared_3912_ = v_isSharedCheck_4026_;
goto v_resetjp_3910_;
}
v_resetjp_3910_:
{
size_t v___x_3913_; size_t v___x_3914_; uint8_t v___x_3915_; 
v___x_3913_ = lean_ptr_addr(v_fvarId_3897_);
v___x_3914_ = lean_ptr_addr(v_fvarId_3904_);
v___x_3915_ = lean_usize_dec_eq(v___x_3913_, v___x_3914_);
if (v___x_3915_ == 0)
{
lean_object* v___x_3917_; uint8_t v_isShared_3918_; uint8_t v_isSharedCheck_3925_; 
lean_inc(v_offset_3899_);
lean_inc(v_i_3898_);
v_isSharedCheck_3925_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3925_ == 0)
{
lean_object* v_unused_3926_; lean_object* v_unused_3927_; lean_object* v_unused_3928_; lean_object* v_unused_3929_; lean_object* v_unused_3930_; lean_object* v_unused_3931_; 
v_unused_3926_ = lean_ctor_get(v_code_3431_, 5);
lean_dec(v_unused_3926_);
v_unused_3927_ = lean_ctor_get(v_code_3431_, 4);
lean_dec(v_unused_3927_);
v_unused_3928_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3928_);
v_unused_3929_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3929_);
v_unused_3930_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3930_);
v_unused_3931_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3931_);
v___x_3917_ = v_code_3431_;
v_isShared_3918_ = v_isSharedCheck_3925_;
goto v_resetjp_3916_;
}
else
{
lean_dec(v_code_3431_);
v___x_3917_ = lean_box(0);
v_isShared_3918_ = v_isSharedCheck_3925_;
goto v_resetjp_3916_;
}
v_resetjp_3916_:
{
lean_object* v___x_3920_; 
if (v_isShared_3918_ == 0)
{
lean_ctor_set(v___x_3917_, 5, v_a_3909_);
lean_ctor_set(v___x_3917_, 4, v___x_3907_);
lean_ctor_set(v___x_3917_, 3, v_fvarId_3906_);
lean_ctor_set(v___x_3917_, 0, v_fvarId_3904_);
v___x_3920_ = v___x_3917_;
goto v_reusejp_3919_;
}
else
{
lean_object* v_reuseFailAlloc_3924_; 
v_reuseFailAlloc_3924_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3924_, 0, v_fvarId_3904_);
lean_ctor_set(v_reuseFailAlloc_3924_, 1, v_i_3898_);
lean_ctor_set(v_reuseFailAlloc_3924_, 2, v_offset_3899_);
lean_ctor_set(v_reuseFailAlloc_3924_, 3, v_fvarId_3906_);
lean_ctor_set(v_reuseFailAlloc_3924_, 4, v___x_3907_);
lean_ctor_set(v_reuseFailAlloc_3924_, 5, v_a_3909_);
v___x_3920_ = v_reuseFailAlloc_3924_;
goto v_reusejp_3919_;
}
v_reusejp_3919_:
{
lean_object* v___x_3922_; 
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 0, v___x_3920_);
v___x_3922_ = v___x_3911_;
goto v_reusejp_3921_;
}
else
{
lean_object* v_reuseFailAlloc_3923_; 
v_reuseFailAlloc_3923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3923_, 0, v___x_3920_);
v___x_3922_ = v_reuseFailAlloc_3923_;
goto v_reusejp_3921_;
}
v_reusejp_3921_:
{
return v___x_3922_;
}
}
}
}
else
{
uint8_t v___x_3932_; 
v___x_3932_ = lean_nat_dec_eq(v_i_3898_, v_i_3898_);
if (v___x_3932_ == 0)
{
lean_object* v___x_3934_; uint8_t v_isShared_3935_; uint8_t v_isSharedCheck_3942_; 
lean_inc(v_offset_3899_);
lean_inc(v_i_3898_);
v_isSharedCheck_3942_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3942_ == 0)
{
lean_object* v_unused_3943_; lean_object* v_unused_3944_; lean_object* v_unused_3945_; lean_object* v_unused_3946_; lean_object* v_unused_3947_; lean_object* v_unused_3948_; 
v_unused_3943_ = lean_ctor_get(v_code_3431_, 5);
lean_dec(v_unused_3943_);
v_unused_3944_ = lean_ctor_get(v_code_3431_, 4);
lean_dec(v_unused_3944_);
v_unused_3945_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3945_);
v_unused_3946_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3946_);
v_unused_3947_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3947_);
v_unused_3948_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3948_);
v___x_3934_ = v_code_3431_;
v_isShared_3935_ = v_isSharedCheck_3942_;
goto v_resetjp_3933_;
}
else
{
lean_dec(v_code_3431_);
v___x_3934_ = lean_box(0);
v_isShared_3935_ = v_isSharedCheck_3942_;
goto v_resetjp_3933_;
}
v_resetjp_3933_:
{
lean_object* v___x_3937_; 
if (v_isShared_3935_ == 0)
{
lean_ctor_set(v___x_3934_, 5, v_a_3909_);
lean_ctor_set(v___x_3934_, 4, v___x_3907_);
lean_ctor_set(v___x_3934_, 3, v_fvarId_3906_);
lean_ctor_set(v___x_3934_, 0, v_fvarId_3904_);
v___x_3937_ = v___x_3934_;
goto v_reusejp_3936_;
}
else
{
lean_object* v_reuseFailAlloc_3941_; 
v_reuseFailAlloc_3941_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3941_, 0, v_fvarId_3904_);
lean_ctor_set(v_reuseFailAlloc_3941_, 1, v_i_3898_);
lean_ctor_set(v_reuseFailAlloc_3941_, 2, v_offset_3899_);
lean_ctor_set(v_reuseFailAlloc_3941_, 3, v_fvarId_3906_);
lean_ctor_set(v_reuseFailAlloc_3941_, 4, v___x_3907_);
lean_ctor_set(v_reuseFailAlloc_3941_, 5, v_a_3909_);
v___x_3937_ = v_reuseFailAlloc_3941_;
goto v_reusejp_3936_;
}
v_reusejp_3936_:
{
lean_object* v___x_3939_; 
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 0, v___x_3937_);
v___x_3939_ = v___x_3911_;
goto v_reusejp_3938_;
}
else
{
lean_object* v_reuseFailAlloc_3940_; 
v_reuseFailAlloc_3940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3940_, 0, v___x_3937_);
v___x_3939_ = v_reuseFailAlloc_3940_;
goto v_reusejp_3938_;
}
v_reusejp_3938_:
{
return v___x_3939_;
}
}
}
}
else
{
uint8_t v___x_3949_; 
v___x_3949_ = lean_nat_dec_eq(v_offset_3899_, v_offset_3899_);
if (v___x_3949_ == 0)
{
lean_object* v___x_3951_; uint8_t v_isShared_3952_; uint8_t v_isSharedCheck_3959_; 
lean_inc(v_offset_3899_);
lean_inc(v_i_3898_);
v_isSharedCheck_3959_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3959_ == 0)
{
lean_object* v_unused_3960_; lean_object* v_unused_3961_; lean_object* v_unused_3962_; lean_object* v_unused_3963_; lean_object* v_unused_3964_; lean_object* v_unused_3965_; 
v_unused_3960_ = lean_ctor_get(v_code_3431_, 5);
lean_dec(v_unused_3960_);
v_unused_3961_ = lean_ctor_get(v_code_3431_, 4);
lean_dec(v_unused_3961_);
v_unused_3962_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3962_);
v_unused_3963_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3963_);
v_unused_3964_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3964_);
v_unused_3965_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3965_);
v___x_3951_ = v_code_3431_;
v_isShared_3952_ = v_isSharedCheck_3959_;
goto v_resetjp_3950_;
}
else
{
lean_dec(v_code_3431_);
v___x_3951_ = lean_box(0);
v_isShared_3952_ = v_isSharedCheck_3959_;
goto v_resetjp_3950_;
}
v_resetjp_3950_:
{
lean_object* v___x_3954_; 
if (v_isShared_3952_ == 0)
{
lean_ctor_set(v___x_3951_, 5, v_a_3909_);
lean_ctor_set(v___x_3951_, 4, v___x_3907_);
lean_ctor_set(v___x_3951_, 3, v_fvarId_3906_);
lean_ctor_set(v___x_3951_, 0, v_fvarId_3904_);
v___x_3954_ = v___x_3951_;
goto v_reusejp_3953_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v_fvarId_3904_);
lean_ctor_set(v_reuseFailAlloc_3958_, 1, v_i_3898_);
lean_ctor_set(v_reuseFailAlloc_3958_, 2, v_offset_3899_);
lean_ctor_set(v_reuseFailAlloc_3958_, 3, v_fvarId_3906_);
lean_ctor_set(v_reuseFailAlloc_3958_, 4, v___x_3907_);
lean_ctor_set(v_reuseFailAlloc_3958_, 5, v_a_3909_);
v___x_3954_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3953_;
}
v_reusejp_3953_:
{
lean_object* v___x_3956_; 
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 0, v___x_3954_);
v___x_3956_ = v___x_3911_;
goto v_reusejp_3955_;
}
else
{
lean_object* v_reuseFailAlloc_3957_; 
v_reuseFailAlloc_3957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3957_, 0, v___x_3954_);
v___x_3956_ = v_reuseFailAlloc_3957_;
goto v_reusejp_3955_;
}
v_reusejp_3955_:
{
return v___x_3956_;
}
}
}
}
else
{
size_t v___x_3966_; size_t v___x_3967_; uint8_t v___x_3968_; 
v___x_3966_ = lean_ptr_addr(v_y_3900_);
v___x_3967_ = lean_ptr_addr(v_fvarId_3906_);
v___x_3968_ = lean_usize_dec_eq(v___x_3966_, v___x_3967_);
if (v___x_3968_ == 0)
{
lean_object* v___x_3970_; uint8_t v_isShared_3971_; uint8_t v_isSharedCheck_3978_; 
lean_inc(v_offset_3899_);
lean_inc(v_i_3898_);
v_isSharedCheck_3978_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3978_ == 0)
{
lean_object* v_unused_3979_; lean_object* v_unused_3980_; lean_object* v_unused_3981_; lean_object* v_unused_3982_; lean_object* v_unused_3983_; lean_object* v_unused_3984_; 
v_unused_3979_ = lean_ctor_get(v_code_3431_, 5);
lean_dec(v_unused_3979_);
v_unused_3980_ = lean_ctor_get(v_code_3431_, 4);
lean_dec(v_unused_3980_);
v_unused_3981_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_3981_);
v_unused_3982_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_3982_);
v_unused_3983_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_3983_);
v_unused_3984_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_3984_);
v___x_3970_ = v_code_3431_;
v_isShared_3971_ = v_isSharedCheck_3978_;
goto v_resetjp_3969_;
}
else
{
lean_dec(v_code_3431_);
v___x_3970_ = lean_box(0);
v_isShared_3971_ = v_isSharedCheck_3978_;
goto v_resetjp_3969_;
}
v_resetjp_3969_:
{
lean_object* v___x_3973_; 
if (v_isShared_3971_ == 0)
{
lean_ctor_set(v___x_3970_, 5, v_a_3909_);
lean_ctor_set(v___x_3970_, 4, v___x_3907_);
lean_ctor_set(v___x_3970_, 3, v_fvarId_3906_);
lean_ctor_set(v___x_3970_, 0, v_fvarId_3904_);
v___x_3973_ = v___x_3970_;
goto v_reusejp_3972_;
}
else
{
lean_object* v_reuseFailAlloc_3977_; 
v_reuseFailAlloc_3977_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3977_, 0, v_fvarId_3904_);
lean_ctor_set(v_reuseFailAlloc_3977_, 1, v_i_3898_);
lean_ctor_set(v_reuseFailAlloc_3977_, 2, v_offset_3899_);
lean_ctor_set(v_reuseFailAlloc_3977_, 3, v_fvarId_3906_);
lean_ctor_set(v_reuseFailAlloc_3977_, 4, v___x_3907_);
lean_ctor_set(v_reuseFailAlloc_3977_, 5, v_a_3909_);
v___x_3973_ = v_reuseFailAlloc_3977_;
goto v_reusejp_3972_;
}
v_reusejp_3972_:
{
lean_object* v___x_3975_; 
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 0, v___x_3973_);
v___x_3975_ = v___x_3911_;
goto v_reusejp_3974_;
}
else
{
lean_object* v_reuseFailAlloc_3976_; 
v_reuseFailAlloc_3976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3976_, 0, v___x_3973_);
v___x_3975_ = v_reuseFailAlloc_3976_;
goto v_reusejp_3974_;
}
v_reusejp_3974_:
{
return v___x_3975_;
}
}
}
}
else
{
size_t v___x_3985_; size_t v___x_3986_; uint8_t v___x_3987_; 
v___x_3985_ = lean_ptr_addr(v_ty_3901_);
v___x_3986_ = lean_ptr_addr(v___x_3907_);
v___x_3987_ = lean_usize_dec_eq(v___x_3985_, v___x_3986_);
if (v___x_3987_ == 0)
{
lean_object* v___x_3989_; uint8_t v_isShared_3990_; uint8_t v_isSharedCheck_3997_; 
lean_inc(v_offset_3899_);
lean_inc(v_i_3898_);
v_isSharedCheck_3997_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_3997_ == 0)
{
lean_object* v_unused_3998_; lean_object* v_unused_3999_; lean_object* v_unused_4000_; lean_object* v_unused_4001_; lean_object* v_unused_4002_; lean_object* v_unused_4003_; 
v_unused_3998_ = lean_ctor_get(v_code_3431_, 5);
lean_dec(v_unused_3998_);
v_unused_3999_ = lean_ctor_get(v_code_3431_, 4);
lean_dec(v_unused_3999_);
v_unused_4000_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_4000_);
v_unused_4001_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4001_);
v_unused_4002_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4002_);
v_unused_4003_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4003_);
v___x_3989_ = v_code_3431_;
v_isShared_3990_ = v_isSharedCheck_3997_;
goto v_resetjp_3988_;
}
else
{
lean_dec(v_code_3431_);
v___x_3989_ = lean_box(0);
v_isShared_3990_ = v_isSharedCheck_3997_;
goto v_resetjp_3988_;
}
v_resetjp_3988_:
{
lean_object* v___x_3992_; 
if (v_isShared_3990_ == 0)
{
lean_ctor_set(v___x_3989_, 5, v_a_3909_);
lean_ctor_set(v___x_3989_, 4, v___x_3907_);
lean_ctor_set(v___x_3989_, 3, v_fvarId_3906_);
lean_ctor_set(v___x_3989_, 0, v_fvarId_3904_);
v___x_3992_ = v___x_3989_;
goto v_reusejp_3991_;
}
else
{
lean_object* v_reuseFailAlloc_3996_; 
v_reuseFailAlloc_3996_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3996_, 0, v_fvarId_3904_);
lean_ctor_set(v_reuseFailAlloc_3996_, 1, v_i_3898_);
lean_ctor_set(v_reuseFailAlloc_3996_, 2, v_offset_3899_);
lean_ctor_set(v_reuseFailAlloc_3996_, 3, v_fvarId_3906_);
lean_ctor_set(v_reuseFailAlloc_3996_, 4, v___x_3907_);
lean_ctor_set(v_reuseFailAlloc_3996_, 5, v_a_3909_);
v___x_3992_ = v_reuseFailAlloc_3996_;
goto v_reusejp_3991_;
}
v_reusejp_3991_:
{
lean_object* v___x_3994_; 
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 0, v___x_3992_);
v___x_3994_ = v___x_3911_;
goto v_reusejp_3993_;
}
else
{
lean_object* v_reuseFailAlloc_3995_; 
v_reuseFailAlloc_3995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3995_, 0, v___x_3992_);
v___x_3994_ = v_reuseFailAlloc_3995_;
goto v_reusejp_3993_;
}
v_reusejp_3993_:
{
return v___x_3994_;
}
}
}
}
else
{
size_t v___x_4004_; size_t v___x_4005_; uint8_t v___x_4006_; 
v___x_4004_ = lean_ptr_addr(v_k_3902_);
v___x_4005_ = lean_ptr_addr(v_a_3909_);
v___x_4006_ = lean_usize_dec_eq(v___x_4004_, v___x_4005_);
if (v___x_4006_ == 0)
{
lean_object* v___x_4008_; uint8_t v_isShared_4009_; uint8_t v_isSharedCheck_4016_; 
lean_inc(v_offset_3899_);
lean_inc(v_i_3898_);
v_isSharedCheck_4016_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4016_ == 0)
{
lean_object* v_unused_4017_; lean_object* v_unused_4018_; lean_object* v_unused_4019_; lean_object* v_unused_4020_; lean_object* v_unused_4021_; lean_object* v_unused_4022_; 
v_unused_4017_ = lean_ctor_get(v_code_3431_, 5);
lean_dec(v_unused_4017_);
v_unused_4018_ = lean_ctor_get(v_code_3431_, 4);
lean_dec(v_unused_4018_);
v_unused_4019_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_4019_);
v_unused_4020_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4020_);
v_unused_4021_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4021_);
v_unused_4022_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4022_);
v___x_4008_ = v_code_3431_;
v_isShared_4009_ = v_isSharedCheck_4016_;
goto v_resetjp_4007_;
}
else
{
lean_dec(v_code_3431_);
v___x_4008_ = lean_box(0);
v_isShared_4009_ = v_isSharedCheck_4016_;
goto v_resetjp_4007_;
}
v_resetjp_4007_:
{
lean_object* v___x_4011_; 
if (v_isShared_4009_ == 0)
{
lean_ctor_set(v___x_4008_, 5, v_a_3909_);
lean_ctor_set(v___x_4008_, 4, v___x_3907_);
lean_ctor_set(v___x_4008_, 3, v_fvarId_3906_);
lean_ctor_set(v___x_4008_, 0, v_fvarId_3904_);
v___x_4011_ = v___x_4008_;
goto v_reusejp_4010_;
}
else
{
lean_object* v_reuseFailAlloc_4015_; 
v_reuseFailAlloc_4015_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4015_, 0, v_fvarId_3904_);
lean_ctor_set(v_reuseFailAlloc_4015_, 1, v_i_3898_);
lean_ctor_set(v_reuseFailAlloc_4015_, 2, v_offset_3899_);
lean_ctor_set(v_reuseFailAlloc_4015_, 3, v_fvarId_3906_);
lean_ctor_set(v_reuseFailAlloc_4015_, 4, v___x_3907_);
lean_ctor_set(v_reuseFailAlloc_4015_, 5, v_a_3909_);
v___x_4011_ = v_reuseFailAlloc_4015_;
goto v_reusejp_4010_;
}
v_reusejp_4010_:
{
lean_object* v___x_4013_; 
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 0, v___x_4011_);
v___x_4013_ = v___x_3911_;
goto v_reusejp_4012_;
}
else
{
lean_object* v_reuseFailAlloc_4014_; 
v_reuseFailAlloc_4014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4014_, 0, v___x_4011_);
v___x_4013_ = v_reuseFailAlloc_4014_;
goto v_reusejp_4012_;
}
v_reusejp_4012_:
{
return v___x_4013_;
}
}
}
}
else
{
lean_object* v___x_4024_; 
lean_dec(v_a_3909_);
lean_dec_ref(v___x_3907_);
lean_dec(v_fvarId_3906_);
lean_dec(v_fvarId_3904_);
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 0, v_code_3431_);
v___x_4024_ = v___x_3911_;
goto v_reusejp_4023_;
}
else
{
lean_object* v_reuseFailAlloc_4025_; 
v_reuseFailAlloc_4025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4025_, 0, v_code_3431_);
v___x_4024_ = v_reuseFailAlloc_4025_;
goto v_reusejp_4023_;
}
v_reusejp_4023_:
{
return v___x_4024_;
}
}
}
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_3907_);
lean_dec(v_fvarId_3906_);
lean_dec(v_fvarId_3904_);
lean_dec_ref_known(v_code_3431_, 6);
return v___x_3908_;
}
}
else
{
lean_object* v___x_4027_; 
lean_dec(v_fvarId_3904_);
lean_dec_ref_known(v_code_3431_, 6);
v___x_4027_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_4027_;
}
}
else
{
lean_object* v___x_4028_; 
lean_dec_ref_known(v_code_3431_, 6);
v___x_4028_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_4028_;
}
}
case 10:
{
lean_object* v_fvarId_4029_; lean_object* v_cidx_4030_; lean_object* v_k_4031_; lean_object* v___x_4032_; 
v_fvarId_4029_ = lean_ctor_get(v_code_3431_, 0);
v_cidx_4030_ = lean_ctor_get(v_code_3431_, 1);
v_k_4031_ = lean_ctor_get(v_code_3431_, 2);
lean_inc(v_fvarId_4029_);
v___x_4032_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_fvarId_4029_, v_t_3430_);
if (lean_obj_tag(v___x_4032_) == 0)
{
lean_object* v_fvarId_4033_; lean_object* v___x_4034_; 
v_fvarId_4033_ = lean_ctor_get(v___x_4032_, 0);
lean_inc(v_fvarId_4033_);
lean_dec_ref_known(v___x_4032_, 1);
lean_inc_ref(v_k_4031_);
v___x_4034_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_4031_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_4034_) == 0)
{
lean_object* v_a_4035_; lean_object* v___x_4037_; uint8_t v_isShared_4038_; uint8_t v_isSharedCheck_4088_; 
v_a_4035_ = lean_ctor_get(v___x_4034_, 0);
v_isSharedCheck_4088_ = !lean_is_exclusive(v___x_4034_);
if (v_isSharedCheck_4088_ == 0)
{
v___x_4037_ = v___x_4034_;
v_isShared_4038_ = v_isSharedCheck_4088_;
goto v_resetjp_4036_;
}
else
{
lean_inc(v_a_4035_);
lean_dec(v___x_4034_);
v___x_4037_ = lean_box(0);
v_isShared_4038_ = v_isSharedCheck_4088_;
goto v_resetjp_4036_;
}
v_resetjp_4036_:
{
size_t v___x_4039_; size_t v___x_4040_; uint8_t v___x_4041_; 
v___x_4039_ = lean_ptr_addr(v_fvarId_4029_);
v___x_4040_ = lean_ptr_addr(v_fvarId_4033_);
v___x_4041_ = lean_usize_dec_eq(v___x_4039_, v___x_4040_);
if (v___x_4041_ == 0)
{
lean_object* v___x_4043_; uint8_t v_isShared_4044_; uint8_t v_isSharedCheck_4051_; 
lean_inc(v_cidx_4030_);
v_isSharedCheck_4051_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4051_ == 0)
{
lean_object* v_unused_4052_; lean_object* v_unused_4053_; lean_object* v_unused_4054_; 
v_unused_4052_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4052_);
v_unused_4053_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4053_);
v_unused_4054_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4054_);
v___x_4043_ = v_code_3431_;
v_isShared_4044_ = v_isSharedCheck_4051_;
goto v_resetjp_4042_;
}
else
{
lean_dec(v_code_3431_);
v___x_4043_ = lean_box(0);
v_isShared_4044_ = v_isSharedCheck_4051_;
goto v_resetjp_4042_;
}
v_resetjp_4042_:
{
lean_object* v___x_4046_; 
if (v_isShared_4044_ == 0)
{
lean_ctor_set(v___x_4043_, 2, v_a_4035_);
lean_ctor_set(v___x_4043_, 0, v_fvarId_4033_);
v___x_4046_ = v___x_4043_;
goto v_reusejp_4045_;
}
else
{
lean_object* v_reuseFailAlloc_4050_; 
v_reuseFailAlloc_4050_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4050_, 0, v_fvarId_4033_);
lean_ctor_set(v_reuseFailAlloc_4050_, 1, v_cidx_4030_);
lean_ctor_set(v_reuseFailAlloc_4050_, 2, v_a_4035_);
v___x_4046_ = v_reuseFailAlloc_4050_;
goto v_reusejp_4045_;
}
v_reusejp_4045_:
{
lean_object* v___x_4048_; 
if (v_isShared_4038_ == 0)
{
lean_ctor_set(v___x_4037_, 0, v___x_4046_);
v___x_4048_ = v___x_4037_;
goto v_reusejp_4047_;
}
else
{
lean_object* v_reuseFailAlloc_4049_; 
v_reuseFailAlloc_4049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4049_, 0, v___x_4046_);
v___x_4048_ = v_reuseFailAlloc_4049_;
goto v_reusejp_4047_;
}
v_reusejp_4047_:
{
return v___x_4048_;
}
}
}
}
else
{
uint8_t v___x_4055_; 
v___x_4055_ = lean_nat_dec_eq(v_cidx_4030_, v_cidx_4030_);
if (v___x_4055_ == 0)
{
lean_object* v___x_4057_; uint8_t v_isShared_4058_; uint8_t v_isSharedCheck_4065_; 
lean_inc(v_cidx_4030_);
v_isSharedCheck_4065_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4065_ == 0)
{
lean_object* v_unused_4066_; lean_object* v_unused_4067_; lean_object* v_unused_4068_; 
v_unused_4066_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4066_);
v_unused_4067_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4067_);
v_unused_4068_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4068_);
v___x_4057_ = v_code_3431_;
v_isShared_4058_ = v_isSharedCheck_4065_;
goto v_resetjp_4056_;
}
else
{
lean_dec(v_code_3431_);
v___x_4057_ = lean_box(0);
v_isShared_4058_ = v_isSharedCheck_4065_;
goto v_resetjp_4056_;
}
v_resetjp_4056_:
{
lean_object* v___x_4060_; 
if (v_isShared_4058_ == 0)
{
lean_ctor_set(v___x_4057_, 2, v_a_4035_);
lean_ctor_set(v___x_4057_, 0, v_fvarId_4033_);
v___x_4060_ = v___x_4057_;
goto v_reusejp_4059_;
}
else
{
lean_object* v_reuseFailAlloc_4064_; 
v_reuseFailAlloc_4064_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4064_, 0, v_fvarId_4033_);
lean_ctor_set(v_reuseFailAlloc_4064_, 1, v_cidx_4030_);
lean_ctor_set(v_reuseFailAlloc_4064_, 2, v_a_4035_);
v___x_4060_ = v_reuseFailAlloc_4064_;
goto v_reusejp_4059_;
}
v_reusejp_4059_:
{
lean_object* v___x_4062_; 
if (v_isShared_4038_ == 0)
{
lean_ctor_set(v___x_4037_, 0, v___x_4060_);
v___x_4062_ = v___x_4037_;
goto v_reusejp_4061_;
}
else
{
lean_object* v_reuseFailAlloc_4063_; 
v_reuseFailAlloc_4063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4063_, 0, v___x_4060_);
v___x_4062_ = v_reuseFailAlloc_4063_;
goto v_reusejp_4061_;
}
v_reusejp_4061_:
{
return v___x_4062_;
}
}
}
}
else
{
size_t v___x_4069_; size_t v___x_4070_; uint8_t v___x_4071_; 
v___x_4069_ = lean_ptr_addr(v_k_4031_);
v___x_4070_ = lean_ptr_addr(v_a_4035_);
v___x_4071_ = lean_usize_dec_eq(v___x_4069_, v___x_4070_);
if (v___x_4071_ == 0)
{
lean_object* v___x_4073_; uint8_t v_isShared_4074_; uint8_t v_isSharedCheck_4081_; 
lean_inc(v_cidx_4030_);
v_isSharedCheck_4081_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4081_ == 0)
{
lean_object* v_unused_4082_; lean_object* v_unused_4083_; lean_object* v_unused_4084_; 
v_unused_4082_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4082_);
v_unused_4083_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4083_);
v_unused_4084_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4084_);
v___x_4073_ = v_code_3431_;
v_isShared_4074_ = v_isSharedCheck_4081_;
goto v_resetjp_4072_;
}
else
{
lean_dec(v_code_3431_);
v___x_4073_ = lean_box(0);
v_isShared_4074_ = v_isSharedCheck_4081_;
goto v_resetjp_4072_;
}
v_resetjp_4072_:
{
lean_object* v___x_4076_; 
if (v_isShared_4074_ == 0)
{
lean_ctor_set(v___x_4073_, 2, v_a_4035_);
lean_ctor_set(v___x_4073_, 0, v_fvarId_4033_);
v___x_4076_ = v___x_4073_;
goto v_reusejp_4075_;
}
else
{
lean_object* v_reuseFailAlloc_4080_; 
v_reuseFailAlloc_4080_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4080_, 0, v_fvarId_4033_);
lean_ctor_set(v_reuseFailAlloc_4080_, 1, v_cidx_4030_);
lean_ctor_set(v_reuseFailAlloc_4080_, 2, v_a_4035_);
v___x_4076_ = v_reuseFailAlloc_4080_;
goto v_reusejp_4075_;
}
v_reusejp_4075_:
{
lean_object* v___x_4078_; 
if (v_isShared_4038_ == 0)
{
lean_ctor_set(v___x_4037_, 0, v___x_4076_);
v___x_4078_ = v___x_4037_;
goto v_reusejp_4077_;
}
else
{
lean_object* v_reuseFailAlloc_4079_; 
v_reuseFailAlloc_4079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4079_, 0, v___x_4076_);
v___x_4078_ = v_reuseFailAlloc_4079_;
goto v_reusejp_4077_;
}
v_reusejp_4077_:
{
return v___x_4078_;
}
}
}
}
else
{
lean_object* v___x_4086_; 
lean_dec(v_a_4035_);
lean_dec(v_fvarId_4033_);
if (v_isShared_4038_ == 0)
{
lean_ctor_set(v___x_4037_, 0, v_code_3431_);
v___x_4086_ = v___x_4037_;
goto v_reusejp_4085_;
}
else
{
lean_object* v_reuseFailAlloc_4087_; 
v_reuseFailAlloc_4087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4087_, 0, v_code_3431_);
v___x_4086_ = v_reuseFailAlloc_4087_;
goto v_reusejp_4085_;
}
v_reusejp_4085_:
{
return v___x_4086_;
}
}
}
}
}
}
else
{
lean_dec(v_fvarId_4033_);
lean_dec_ref_known(v_code_3431_, 3);
return v___x_4034_;
}
}
else
{
lean_object* v___x_4089_; 
lean_dec_ref_known(v_code_3431_, 3);
v___x_4089_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_4089_;
}
}
case 11:
{
lean_object* v_fvarId_4090_; lean_object* v_n_4091_; uint8_t v_check_4092_; uint8_t v_persistent_4093_; lean_object* v_k_4094_; lean_object* v___x_4095_; 
v_fvarId_4090_ = lean_ctor_get(v_code_3431_, 0);
v_n_4091_ = lean_ctor_get(v_code_3431_, 1);
v_check_4092_ = lean_ctor_get_uint8(v_code_3431_, sizeof(void*)*3);
v_persistent_4093_ = lean_ctor_get_uint8(v_code_3431_, sizeof(void*)*3 + 1);
v_k_4094_ = lean_ctor_get(v_code_3431_, 2);
lean_inc(v_fvarId_4090_);
v___x_4095_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_fvarId_4090_, v_t_3430_);
if (lean_obj_tag(v___x_4095_) == 0)
{
lean_object* v_fvarId_4096_; lean_object* v___x_4097_; 
v_fvarId_4096_ = lean_ctor_get(v___x_4095_, 0);
lean_inc(v_fvarId_4096_);
lean_dec_ref_known(v___x_4095_, 1);
lean_inc_ref(v_k_4094_);
v___x_4097_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_4094_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_4097_) == 0)
{
lean_object* v_a_4098_; lean_object* v___x_4100_; uint8_t v_isShared_4101_; uint8_t v_isSharedCheck_4151_; 
v_a_4098_ = lean_ctor_get(v___x_4097_, 0);
v_isSharedCheck_4151_ = !lean_is_exclusive(v___x_4097_);
if (v_isSharedCheck_4151_ == 0)
{
v___x_4100_ = v___x_4097_;
v_isShared_4101_ = v_isSharedCheck_4151_;
goto v_resetjp_4099_;
}
else
{
lean_inc(v_a_4098_);
lean_dec(v___x_4097_);
v___x_4100_ = lean_box(0);
v_isShared_4101_ = v_isSharedCheck_4151_;
goto v_resetjp_4099_;
}
v_resetjp_4099_:
{
size_t v___x_4102_; size_t v___x_4103_; uint8_t v___x_4104_; 
v___x_4102_ = lean_ptr_addr(v_fvarId_4090_);
v___x_4103_ = lean_ptr_addr(v_fvarId_4096_);
v___x_4104_ = lean_usize_dec_eq(v___x_4102_, v___x_4103_);
if (v___x_4104_ == 0)
{
lean_object* v___x_4106_; uint8_t v_isShared_4107_; uint8_t v_isSharedCheck_4114_; 
lean_inc(v_n_4091_);
v_isSharedCheck_4114_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4114_ == 0)
{
lean_object* v_unused_4115_; lean_object* v_unused_4116_; lean_object* v_unused_4117_; 
v_unused_4115_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4115_);
v_unused_4116_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4116_);
v_unused_4117_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4117_);
v___x_4106_ = v_code_3431_;
v_isShared_4107_ = v_isSharedCheck_4114_;
goto v_resetjp_4105_;
}
else
{
lean_dec(v_code_3431_);
v___x_4106_ = lean_box(0);
v_isShared_4107_ = v_isSharedCheck_4114_;
goto v_resetjp_4105_;
}
v_resetjp_4105_:
{
lean_object* v___x_4109_; 
if (v_isShared_4107_ == 0)
{
lean_ctor_set(v___x_4106_, 2, v_a_4098_);
lean_ctor_set(v___x_4106_, 0, v_fvarId_4096_);
v___x_4109_ = v___x_4106_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4113_; 
v_reuseFailAlloc_4113_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_4113_, 0, v_fvarId_4096_);
lean_ctor_set(v_reuseFailAlloc_4113_, 1, v_n_4091_);
lean_ctor_set(v_reuseFailAlloc_4113_, 2, v_a_4098_);
lean_ctor_set_uint8(v_reuseFailAlloc_4113_, sizeof(void*)*3, v_check_4092_);
lean_ctor_set_uint8(v_reuseFailAlloc_4113_, sizeof(void*)*3 + 1, v_persistent_4093_);
v___x_4109_ = v_reuseFailAlloc_4113_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
lean_object* v___x_4111_; 
if (v_isShared_4101_ == 0)
{
lean_ctor_set(v___x_4100_, 0, v___x_4109_);
v___x_4111_ = v___x_4100_;
goto v_reusejp_4110_;
}
else
{
lean_object* v_reuseFailAlloc_4112_; 
v_reuseFailAlloc_4112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4112_, 0, v___x_4109_);
v___x_4111_ = v_reuseFailAlloc_4112_;
goto v_reusejp_4110_;
}
v_reusejp_4110_:
{
return v___x_4111_;
}
}
}
}
else
{
uint8_t v___x_4118_; 
v___x_4118_ = lean_nat_dec_eq(v_n_4091_, v_n_4091_);
if (v___x_4118_ == 0)
{
lean_object* v___x_4120_; uint8_t v_isShared_4121_; uint8_t v_isSharedCheck_4128_; 
lean_inc(v_n_4091_);
v_isSharedCheck_4128_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4128_ == 0)
{
lean_object* v_unused_4129_; lean_object* v_unused_4130_; lean_object* v_unused_4131_; 
v_unused_4129_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4129_);
v_unused_4130_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4130_);
v_unused_4131_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4131_);
v___x_4120_ = v_code_3431_;
v_isShared_4121_ = v_isSharedCheck_4128_;
goto v_resetjp_4119_;
}
else
{
lean_dec(v_code_3431_);
v___x_4120_ = lean_box(0);
v_isShared_4121_ = v_isSharedCheck_4128_;
goto v_resetjp_4119_;
}
v_resetjp_4119_:
{
lean_object* v___x_4123_; 
if (v_isShared_4121_ == 0)
{
lean_ctor_set(v___x_4120_, 2, v_a_4098_);
lean_ctor_set(v___x_4120_, 0, v_fvarId_4096_);
v___x_4123_ = v___x_4120_;
goto v_reusejp_4122_;
}
else
{
lean_object* v_reuseFailAlloc_4127_; 
v_reuseFailAlloc_4127_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_4127_, 0, v_fvarId_4096_);
lean_ctor_set(v_reuseFailAlloc_4127_, 1, v_n_4091_);
lean_ctor_set(v_reuseFailAlloc_4127_, 2, v_a_4098_);
lean_ctor_set_uint8(v_reuseFailAlloc_4127_, sizeof(void*)*3, v_check_4092_);
lean_ctor_set_uint8(v_reuseFailAlloc_4127_, sizeof(void*)*3 + 1, v_persistent_4093_);
v___x_4123_ = v_reuseFailAlloc_4127_;
goto v_reusejp_4122_;
}
v_reusejp_4122_:
{
lean_object* v___x_4125_; 
if (v_isShared_4101_ == 0)
{
lean_ctor_set(v___x_4100_, 0, v___x_4123_);
v___x_4125_ = v___x_4100_;
goto v_reusejp_4124_;
}
else
{
lean_object* v_reuseFailAlloc_4126_; 
v_reuseFailAlloc_4126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4126_, 0, v___x_4123_);
v___x_4125_ = v_reuseFailAlloc_4126_;
goto v_reusejp_4124_;
}
v_reusejp_4124_:
{
return v___x_4125_;
}
}
}
}
else
{
size_t v___x_4132_; size_t v___x_4133_; uint8_t v___x_4134_; 
v___x_4132_ = lean_ptr_addr(v_k_4094_);
v___x_4133_ = lean_ptr_addr(v_a_4098_);
v___x_4134_ = lean_usize_dec_eq(v___x_4132_, v___x_4133_);
if (v___x_4134_ == 0)
{
lean_object* v___x_4136_; uint8_t v_isShared_4137_; uint8_t v_isSharedCheck_4144_; 
lean_inc(v_n_4091_);
v_isSharedCheck_4144_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4144_ == 0)
{
lean_object* v_unused_4145_; lean_object* v_unused_4146_; lean_object* v_unused_4147_; 
v_unused_4145_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4145_);
v_unused_4146_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4146_);
v_unused_4147_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4147_);
v___x_4136_ = v_code_3431_;
v_isShared_4137_ = v_isSharedCheck_4144_;
goto v_resetjp_4135_;
}
else
{
lean_dec(v_code_3431_);
v___x_4136_ = lean_box(0);
v_isShared_4137_ = v_isSharedCheck_4144_;
goto v_resetjp_4135_;
}
v_resetjp_4135_:
{
lean_object* v___x_4139_; 
if (v_isShared_4137_ == 0)
{
lean_ctor_set(v___x_4136_, 2, v_a_4098_);
lean_ctor_set(v___x_4136_, 0, v_fvarId_4096_);
v___x_4139_ = v___x_4136_;
goto v_reusejp_4138_;
}
else
{
lean_object* v_reuseFailAlloc_4143_; 
v_reuseFailAlloc_4143_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_4143_, 0, v_fvarId_4096_);
lean_ctor_set(v_reuseFailAlloc_4143_, 1, v_n_4091_);
lean_ctor_set(v_reuseFailAlloc_4143_, 2, v_a_4098_);
lean_ctor_set_uint8(v_reuseFailAlloc_4143_, sizeof(void*)*3, v_check_4092_);
lean_ctor_set_uint8(v_reuseFailAlloc_4143_, sizeof(void*)*3 + 1, v_persistent_4093_);
v___x_4139_ = v_reuseFailAlloc_4143_;
goto v_reusejp_4138_;
}
v_reusejp_4138_:
{
lean_object* v___x_4141_; 
if (v_isShared_4101_ == 0)
{
lean_ctor_set(v___x_4100_, 0, v___x_4139_);
v___x_4141_ = v___x_4100_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4142_; 
v_reuseFailAlloc_4142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4142_, 0, v___x_4139_);
v___x_4141_ = v_reuseFailAlloc_4142_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
return v___x_4141_;
}
}
}
}
else
{
lean_object* v___x_4149_; 
lean_dec(v_a_4098_);
lean_dec(v_fvarId_4096_);
if (v_isShared_4101_ == 0)
{
lean_ctor_set(v___x_4100_, 0, v_code_3431_);
v___x_4149_ = v___x_4100_;
goto v_reusejp_4148_;
}
else
{
lean_object* v_reuseFailAlloc_4150_; 
v_reuseFailAlloc_4150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4150_, 0, v_code_3431_);
v___x_4149_ = v_reuseFailAlloc_4150_;
goto v_reusejp_4148_;
}
v_reusejp_4148_:
{
return v___x_4149_;
}
}
}
}
}
}
else
{
lean_dec(v_fvarId_4096_);
lean_dec_ref_known(v_code_3431_, 3);
return v___x_4097_;
}
}
else
{
lean_object* v___x_4152_; 
lean_dec_ref_known(v_code_3431_, 3);
v___x_4152_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_4152_;
}
}
case 12:
{
lean_object* v_fvarId_4153_; lean_object* v_n_4154_; uint8_t v_check_4155_; uint8_t v_persistent_4156_; lean_object* v_objs_x3f_4157_; lean_object* v_k_4158_; lean_object* v___x_4159_; 
v_fvarId_4153_ = lean_ctor_get(v_code_3431_, 0);
v_n_4154_ = lean_ctor_get(v_code_3431_, 1);
v_check_4155_ = lean_ctor_get_uint8(v_code_3431_, sizeof(void*)*4);
v_persistent_4156_ = lean_ctor_get_uint8(v_code_3431_, sizeof(void*)*4 + 1);
v_objs_x3f_4157_ = lean_ctor_get(v_code_3431_, 2);
v_k_4158_ = lean_ctor_get(v_code_3431_, 3);
lean_inc(v_fvarId_4153_);
v___x_4159_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_fvarId_4153_, v_t_3430_);
if (lean_obj_tag(v___x_4159_) == 0)
{
lean_object* v_fvarId_4160_; lean_object* v___x_4161_; 
v_fvarId_4160_ = lean_ctor_get(v___x_4159_, 0);
lean_inc(v_fvarId_4160_);
lean_dec_ref_known(v___x_4159_, 1);
lean_inc_ref(v_k_4158_);
v___x_4161_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_4158_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_4161_) == 0)
{
lean_object* v_a_4162_; lean_object* v___x_4164_; uint8_t v_isShared_4165_; uint8_t v_isSharedCheck_4235_; 
v_a_4162_ = lean_ctor_get(v___x_4161_, 0);
v_isSharedCheck_4235_ = !lean_is_exclusive(v___x_4161_);
if (v_isSharedCheck_4235_ == 0)
{
v___x_4164_ = v___x_4161_;
v_isShared_4165_ = v_isSharedCheck_4235_;
goto v_resetjp_4163_;
}
else
{
lean_inc(v_a_4162_);
lean_dec(v___x_4161_);
v___x_4164_ = lean_box(0);
v_isShared_4165_ = v_isSharedCheck_4235_;
goto v_resetjp_4163_;
}
v_resetjp_4163_:
{
size_t v___x_4166_; size_t v___x_4167_; uint8_t v___x_4168_; 
v___x_4166_ = lean_ptr_addr(v_fvarId_4153_);
v___x_4167_ = lean_ptr_addr(v_fvarId_4160_);
v___x_4168_ = lean_usize_dec_eq(v___x_4166_, v___x_4167_);
if (v___x_4168_ == 0)
{
lean_object* v___x_4170_; uint8_t v_isShared_4171_; uint8_t v_isSharedCheck_4178_; 
lean_inc(v_objs_x3f_4157_);
lean_inc(v_n_4154_);
v_isSharedCheck_4178_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4178_ == 0)
{
lean_object* v_unused_4179_; lean_object* v_unused_4180_; lean_object* v_unused_4181_; lean_object* v_unused_4182_; 
v_unused_4179_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_4179_);
v_unused_4180_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4180_);
v_unused_4181_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4181_);
v_unused_4182_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4182_);
v___x_4170_ = v_code_3431_;
v_isShared_4171_ = v_isSharedCheck_4178_;
goto v_resetjp_4169_;
}
else
{
lean_dec(v_code_3431_);
v___x_4170_ = lean_box(0);
v_isShared_4171_ = v_isSharedCheck_4178_;
goto v_resetjp_4169_;
}
v_resetjp_4169_:
{
lean_object* v___x_4173_; 
if (v_isShared_4171_ == 0)
{
lean_ctor_set(v___x_4170_, 3, v_a_4162_);
lean_ctor_set(v___x_4170_, 0, v_fvarId_4160_);
v___x_4173_ = v___x_4170_;
goto v_reusejp_4172_;
}
else
{
lean_object* v_reuseFailAlloc_4177_; 
v_reuseFailAlloc_4177_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4177_, 0, v_fvarId_4160_);
lean_ctor_set(v_reuseFailAlloc_4177_, 1, v_n_4154_);
lean_ctor_set(v_reuseFailAlloc_4177_, 2, v_objs_x3f_4157_);
lean_ctor_set(v_reuseFailAlloc_4177_, 3, v_a_4162_);
lean_ctor_set_uint8(v_reuseFailAlloc_4177_, sizeof(void*)*4, v_check_4155_);
lean_ctor_set_uint8(v_reuseFailAlloc_4177_, sizeof(void*)*4 + 1, v_persistent_4156_);
v___x_4173_ = v_reuseFailAlloc_4177_;
goto v_reusejp_4172_;
}
v_reusejp_4172_:
{
lean_object* v___x_4175_; 
if (v_isShared_4165_ == 0)
{
lean_ctor_set(v___x_4164_, 0, v___x_4173_);
v___x_4175_ = v___x_4164_;
goto v_reusejp_4174_;
}
else
{
lean_object* v_reuseFailAlloc_4176_; 
v_reuseFailAlloc_4176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4176_, 0, v___x_4173_);
v___x_4175_ = v_reuseFailAlloc_4176_;
goto v_reusejp_4174_;
}
v_reusejp_4174_:
{
return v___x_4175_;
}
}
}
}
else
{
uint8_t v___x_4183_; 
v___x_4183_ = lean_nat_dec_eq(v_n_4154_, v_n_4154_);
if (v___x_4183_ == 0)
{
lean_object* v___x_4185_; uint8_t v_isShared_4186_; uint8_t v_isSharedCheck_4193_; 
lean_inc(v_objs_x3f_4157_);
lean_inc(v_n_4154_);
v_isSharedCheck_4193_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4193_ == 0)
{
lean_object* v_unused_4194_; lean_object* v_unused_4195_; lean_object* v_unused_4196_; lean_object* v_unused_4197_; 
v_unused_4194_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_4194_);
v_unused_4195_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4195_);
v_unused_4196_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4196_);
v_unused_4197_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4197_);
v___x_4185_ = v_code_3431_;
v_isShared_4186_ = v_isSharedCheck_4193_;
goto v_resetjp_4184_;
}
else
{
lean_dec(v_code_3431_);
v___x_4185_ = lean_box(0);
v_isShared_4186_ = v_isSharedCheck_4193_;
goto v_resetjp_4184_;
}
v_resetjp_4184_:
{
lean_object* v___x_4188_; 
if (v_isShared_4186_ == 0)
{
lean_ctor_set(v___x_4185_, 3, v_a_4162_);
lean_ctor_set(v___x_4185_, 0, v_fvarId_4160_);
v___x_4188_ = v___x_4185_;
goto v_reusejp_4187_;
}
else
{
lean_object* v_reuseFailAlloc_4192_; 
v_reuseFailAlloc_4192_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4192_, 0, v_fvarId_4160_);
lean_ctor_set(v_reuseFailAlloc_4192_, 1, v_n_4154_);
lean_ctor_set(v_reuseFailAlloc_4192_, 2, v_objs_x3f_4157_);
lean_ctor_set(v_reuseFailAlloc_4192_, 3, v_a_4162_);
lean_ctor_set_uint8(v_reuseFailAlloc_4192_, sizeof(void*)*4, v_check_4155_);
lean_ctor_set_uint8(v_reuseFailAlloc_4192_, sizeof(void*)*4 + 1, v_persistent_4156_);
v___x_4188_ = v_reuseFailAlloc_4192_;
goto v_reusejp_4187_;
}
v_reusejp_4187_:
{
lean_object* v___x_4190_; 
if (v_isShared_4165_ == 0)
{
lean_ctor_set(v___x_4164_, 0, v___x_4188_);
v___x_4190_ = v___x_4164_;
goto v_reusejp_4189_;
}
else
{
lean_object* v_reuseFailAlloc_4191_; 
v_reuseFailAlloc_4191_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4191_, 0, v___x_4188_);
v___x_4190_ = v_reuseFailAlloc_4191_;
goto v_reusejp_4189_;
}
v_reusejp_4189_:
{
return v___x_4190_;
}
}
}
}
else
{
size_t v___x_4198_; size_t v___x_4199_; uint8_t v___x_4200_; 
v___x_4198_ = lean_ptr_addr(v_objs_x3f_4157_);
v___x_4199_ = lean_ptr_addr(v_objs_x3f_4157_);
v___x_4200_ = lean_usize_dec_eq(v___x_4198_, v___x_4199_);
if (v___x_4200_ == 0)
{
lean_object* v___x_4202_; uint8_t v_isShared_4203_; uint8_t v_isSharedCheck_4210_; 
lean_inc(v_objs_x3f_4157_);
lean_inc(v_n_4154_);
v_isSharedCheck_4210_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4210_ == 0)
{
lean_object* v_unused_4211_; lean_object* v_unused_4212_; lean_object* v_unused_4213_; lean_object* v_unused_4214_; 
v_unused_4211_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_4211_);
v_unused_4212_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4212_);
v_unused_4213_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4213_);
v_unused_4214_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4214_);
v___x_4202_ = v_code_3431_;
v_isShared_4203_ = v_isSharedCheck_4210_;
goto v_resetjp_4201_;
}
else
{
lean_dec(v_code_3431_);
v___x_4202_ = lean_box(0);
v_isShared_4203_ = v_isSharedCheck_4210_;
goto v_resetjp_4201_;
}
v_resetjp_4201_:
{
lean_object* v___x_4205_; 
if (v_isShared_4203_ == 0)
{
lean_ctor_set(v___x_4202_, 3, v_a_4162_);
lean_ctor_set(v___x_4202_, 0, v_fvarId_4160_);
v___x_4205_ = v___x_4202_;
goto v_reusejp_4204_;
}
else
{
lean_object* v_reuseFailAlloc_4209_; 
v_reuseFailAlloc_4209_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4209_, 0, v_fvarId_4160_);
lean_ctor_set(v_reuseFailAlloc_4209_, 1, v_n_4154_);
lean_ctor_set(v_reuseFailAlloc_4209_, 2, v_objs_x3f_4157_);
lean_ctor_set(v_reuseFailAlloc_4209_, 3, v_a_4162_);
lean_ctor_set_uint8(v_reuseFailAlloc_4209_, sizeof(void*)*4, v_check_4155_);
lean_ctor_set_uint8(v_reuseFailAlloc_4209_, sizeof(void*)*4 + 1, v_persistent_4156_);
v___x_4205_ = v_reuseFailAlloc_4209_;
goto v_reusejp_4204_;
}
v_reusejp_4204_:
{
lean_object* v___x_4207_; 
if (v_isShared_4165_ == 0)
{
lean_ctor_set(v___x_4164_, 0, v___x_4205_);
v___x_4207_ = v___x_4164_;
goto v_reusejp_4206_;
}
else
{
lean_object* v_reuseFailAlloc_4208_; 
v_reuseFailAlloc_4208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4208_, 0, v___x_4205_);
v___x_4207_ = v_reuseFailAlloc_4208_;
goto v_reusejp_4206_;
}
v_reusejp_4206_:
{
return v___x_4207_;
}
}
}
}
else
{
size_t v___x_4215_; size_t v___x_4216_; uint8_t v___x_4217_; 
v___x_4215_ = lean_ptr_addr(v_k_4158_);
v___x_4216_ = lean_ptr_addr(v_a_4162_);
v___x_4217_ = lean_usize_dec_eq(v___x_4215_, v___x_4216_);
if (v___x_4217_ == 0)
{
lean_object* v___x_4219_; uint8_t v_isShared_4220_; uint8_t v_isSharedCheck_4227_; 
lean_inc(v_objs_x3f_4157_);
lean_inc(v_n_4154_);
v_isSharedCheck_4227_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4227_ == 0)
{
lean_object* v_unused_4228_; lean_object* v_unused_4229_; lean_object* v_unused_4230_; lean_object* v_unused_4231_; 
v_unused_4228_ = lean_ctor_get(v_code_3431_, 3);
lean_dec(v_unused_4228_);
v_unused_4229_ = lean_ctor_get(v_code_3431_, 2);
lean_dec(v_unused_4229_);
v_unused_4230_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4230_);
v_unused_4231_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4231_);
v___x_4219_ = v_code_3431_;
v_isShared_4220_ = v_isSharedCheck_4227_;
goto v_resetjp_4218_;
}
else
{
lean_dec(v_code_3431_);
v___x_4219_ = lean_box(0);
v_isShared_4220_ = v_isSharedCheck_4227_;
goto v_resetjp_4218_;
}
v_resetjp_4218_:
{
lean_object* v___x_4222_; 
if (v_isShared_4220_ == 0)
{
lean_ctor_set(v___x_4219_, 3, v_a_4162_);
lean_ctor_set(v___x_4219_, 0, v_fvarId_4160_);
v___x_4222_ = v___x_4219_;
goto v_reusejp_4221_;
}
else
{
lean_object* v_reuseFailAlloc_4226_; 
v_reuseFailAlloc_4226_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4226_, 0, v_fvarId_4160_);
lean_ctor_set(v_reuseFailAlloc_4226_, 1, v_n_4154_);
lean_ctor_set(v_reuseFailAlloc_4226_, 2, v_objs_x3f_4157_);
lean_ctor_set(v_reuseFailAlloc_4226_, 3, v_a_4162_);
lean_ctor_set_uint8(v_reuseFailAlloc_4226_, sizeof(void*)*4, v_check_4155_);
lean_ctor_set_uint8(v_reuseFailAlloc_4226_, sizeof(void*)*4 + 1, v_persistent_4156_);
v___x_4222_ = v_reuseFailAlloc_4226_;
goto v_reusejp_4221_;
}
v_reusejp_4221_:
{
lean_object* v___x_4224_; 
if (v_isShared_4165_ == 0)
{
lean_ctor_set(v___x_4164_, 0, v___x_4222_);
v___x_4224_ = v___x_4164_;
goto v_reusejp_4223_;
}
else
{
lean_object* v_reuseFailAlloc_4225_; 
v_reuseFailAlloc_4225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4225_, 0, v___x_4222_);
v___x_4224_ = v_reuseFailAlloc_4225_;
goto v_reusejp_4223_;
}
v_reusejp_4223_:
{
return v___x_4224_;
}
}
}
}
else
{
lean_object* v___x_4233_; 
lean_dec(v_a_4162_);
lean_dec(v_fvarId_4160_);
if (v_isShared_4165_ == 0)
{
lean_ctor_set(v___x_4164_, 0, v_code_3431_);
v___x_4233_ = v___x_4164_;
goto v_reusejp_4232_;
}
else
{
lean_object* v_reuseFailAlloc_4234_; 
v_reuseFailAlloc_4234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4234_, 0, v_code_3431_);
v___x_4233_ = v_reuseFailAlloc_4234_;
goto v_reusejp_4232_;
}
v_reusejp_4232_:
{
return v___x_4233_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fvarId_4160_);
lean_dec_ref_known(v_code_3431_, 4);
return v___x_4161_;
}
}
else
{
lean_object* v___x_4236_; 
lean_dec_ref_known(v_code_3431_, 4);
v___x_4236_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_4236_;
}
}
default: 
{
lean_object* v_fvarId_4237_; lean_object* v_k_4238_; lean_object* v___x_4239_; 
v_fvarId_4237_ = lean_ctor_get(v_code_3431_, 0);
v_k_4238_ = lean_ctor_get(v_code_3431_, 1);
lean_inc(v_fvarId_4237_);
v___x_4239_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3432_, v_fvarId_4237_, v_t_3430_);
if (lean_obj_tag(v___x_4239_) == 0)
{
lean_object* v_fvarId_4240_; lean_object* v___x_4241_; 
v_fvarId_4240_ = lean_ctor_get(v___x_4239_, 0);
lean_inc(v_fvarId_4240_);
lean_dec_ref_known(v___x_4239_, 1);
lean_inc_ref(v_k_4238_);
v___x_4241_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3429_, v_t_3430_, v_k_4238_, v_a_3432_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
if (lean_obj_tag(v___x_4241_) == 0)
{
lean_object* v_a_4242_; lean_object* v___x_4244_; uint8_t v_isShared_4245_; uint8_t v_isSharedCheck_4279_; 
v_a_4242_ = lean_ctor_get(v___x_4241_, 0);
v_isSharedCheck_4279_ = !lean_is_exclusive(v___x_4241_);
if (v_isSharedCheck_4279_ == 0)
{
v___x_4244_ = v___x_4241_;
v_isShared_4245_ = v_isSharedCheck_4279_;
goto v_resetjp_4243_;
}
else
{
lean_inc(v_a_4242_);
lean_dec(v___x_4241_);
v___x_4244_ = lean_box(0);
v_isShared_4245_ = v_isSharedCheck_4279_;
goto v_resetjp_4243_;
}
v_resetjp_4243_:
{
size_t v___x_4246_; size_t v___x_4247_; uint8_t v___x_4248_; 
v___x_4246_ = lean_ptr_addr(v_fvarId_4237_);
v___x_4247_ = lean_ptr_addr(v_fvarId_4240_);
v___x_4248_ = lean_usize_dec_eq(v___x_4246_, v___x_4247_);
if (v___x_4248_ == 0)
{
lean_object* v___x_4250_; uint8_t v_isShared_4251_; uint8_t v_isSharedCheck_4258_; 
v_isSharedCheck_4258_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4258_ == 0)
{
lean_object* v_unused_4259_; lean_object* v_unused_4260_; 
v_unused_4259_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4259_);
v_unused_4260_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4260_);
v___x_4250_ = v_code_3431_;
v_isShared_4251_ = v_isSharedCheck_4258_;
goto v_resetjp_4249_;
}
else
{
lean_dec(v_code_3431_);
v___x_4250_ = lean_box(0);
v_isShared_4251_ = v_isSharedCheck_4258_;
goto v_resetjp_4249_;
}
v_resetjp_4249_:
{
lean_object* v___x_4253_; 
if (v_isShared_4251_ == 0)
{
lean_ctor_set(v___x_4250_, 1, v_a_4242_);
lean_ctor_set(v___x_4250_, 0, v_fvarId_4240_);
v___x_4253_ = v___x_4250_;
goto v_reusejp_4252_;
}
else
{
lean_object* v_reuseFailAlloc_4257_; 
v_reuseFailAlloc_4257_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4257_, 0, v_fvarId_4240_);
lean_ctor_set(v_reuseFailAlloc_4257_, 1, v_a_4242_);
v___x_4253_ = v_reuseFailAlloc_4257_;
goto v_reusejp_4252_;
}
v_reusejp_4252_:
{
lean_object* v___x_4255_; 
if (v_isShared_4245_ == 0)
{
lean_ctor_set(v___x_4244_, 0, v___x_4253_);
v___x_4255_ = v___x_4244_;
goto v_reusejp_4254_;
}
else
{
lean_object* v_reuseFailAlloc_4256_; 
v_reuseFailAlloc_4256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4256_, 0, v___x_4253_);
v___x_4255_ = v_reuseFailAlloc_4256_;
goto v_reusejp_4254_;
}
v_reusejp_4254_:
{
return v___x_4255_;
}
}
}
}
else
{
size_t v___x_4261_; size_t v___x_4262_; uint8_t v___x_4263_; 
v___x_4261_ = lean_ptr_addr(v_k_4238_);
v___x_4262_ = lean_ptr_addr(v_a_4242_);
v___x_4263_ = lean_usize_dec_eq(v___x_4261_, v___x_4262_);
if (v___x_4263_ == 0)
{
lean_object* v___x_4265_; uint8_t v_isShared_4266_; uint8_t v_isSharedCheck_4273_; 
v_isSharedCheck_4273_ = !lean_is_exclusive(v_code_3431_);
if (v_isSharedCheck_4273_ == 0)
{
lean_object* v_unused_4274_; lean_object* v_unused_4275_; 
v_unused_4274_ = lean_ctor_get(v_code_3431_, 1);
lean_dec(v_unused_4274_);
v_unused_4275_ = lean_ctor_get(v_code_3431_, 0);
lean_dec(v_unused_4275_);
v___x_4265_ = v_code_3431_;
v_isShared_4266_ = v_isSharedCheck_4273_;
goto v_resetjp_4264_;
}
else
{
lean_dec(v_code_3431_);
v___x_4265_ = lean_box(0);
v_isShared_4266_ = v_isSharedCheck_4273_;
goto v_resetjp_4264_;
}
v_resetjp_4264_:
{
lean_object* v___x_4268_; 
if (v_isShared_4266_ == 0)
{
lean_ctor_set(v___x_4265_, 1, v_a_4242_);
lean_ctor_set(v___x_4265_, 0, v_fvarId_4240_);
v___x_4268_ = v___x_4265_;
goto v_reusejp_4267_;
}
else
{
lean_object* v_reuseFailAlloc_4272_; 
v_reuseFailAlloc_4272_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4272_, 0, v_fvarId_4240_);
lean_ctor_set(v_reuseFailAlloc_4272_, 1, v_a_4242_);
v___x_4268_ = v_reuseFailAlloc_4272_;
goto v_reusejp_4267_;
}
v_reusejp_4267_:
{
lean_object* v___x_4270_; 
if (v_isShared_4245_ == 0)
{
lean_ctor_set(v___x_4244_, 0, v___x_4268_);
v___x_4270_ = v___x_4244_;
goto v_reusejp_4269_;
}
else
{
lean_object* v_reuseFailAlloc_4271_; 
v_reuseFailAlloc_4271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4271_, 0, v___x_4268_);
v___x_4270_ = v_reuseFailAlloc_4271_;
goto v_reusejp_4269_;
}
v_reusejp_4269_:
{
return v___x_4270_;
}
}
}
}
else
{
lean_object* v___x_4277_; 
lean_dec(v_a_4242_);
lean_dec(v_fvarId_4240_);
if (v_isShared_4245_ == 0)
{
lean_ctor_set(v___x_4244_, 0, v_code_3431_);
v___x_4277_ = v___x_4244_;
goto v_reusejp_4276_;
}
else
{
lean_object* v_reuseFailAlloc_4278_; 
v_reuseFailAlloc_4278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4278_, 0, v_code_3431_);
v___x_4277_ = v_reuseFailAlloc_4278_;
goto v_reusejp_4276_;
}
v_reusejp_4276_:
{
return v___x_4277_;
}
}
}
}
}
else
{
lean_dec(v_fvarId_4240_);
lean_dec_ref_known(v_code_3431_, 2);
return v___x_4241_;
}
}
else
{
lean_object* v___x_4280_; 
lean_dec_ref_known(v_code_3431_, 2);
v___x_4280_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3429_, v_a_3433_, v_a_3434_, v_a_3435_, v_a_3436_);
return v___x_4280_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDeclImp(uint8_t v_pu_4281_, uint8_t v_t_4282_, lean_object* v_decl_4283_, lean_object* v_a_4284_, lean_object* v_a_4285_, lean_object* v_a_4286_, lean_object* v_a_4287_, lean_object* v_a_4288_){
_start:
{
lean_object* v_params_4290_; lean_object* v_type_4291_; lean_object* v_value_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; 
v_params_4290_ = lean_ctor_get(v_decl_4283_, 2);
v_type_4291_ = lean_ctor_get(v_decl_4283_, 3);
v_value_4292_ = lean_ctor_get(v_decl_4283_, 4);
lean_inc_ref(v_type_4291_);
v___x_4293_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_4281_, v_a_4284_, v_t_4282_, v_type_4291_);
lean_inc_ref(v_params_4290_);
v___x_4294_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_4281_, v_t_4282_, v_params_4290_, v_a_4284_, v_a_4285_, v_a_4286_, v_a_4287_, v_a_4288_);
if (lean_obj_tag(v___x_4294_) == 0)
{
lean_object* v_a_4295_; lean_object* v___x_4296_; 
v_a_4295_ = lean_ctor_get(v___x_4294_, 0);
lean_inc(v_a_4295_);
lean_dec_ref_known(v___x_4294_, 1);
lean_inc_ref(v_value_4292_);
v___x_4296_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_4281_, v_t_4282_, v_value_4292_, v_a_4284_, v_a_4285_, v_a_4286_, v_a_4287_, v_a_4288_);
if (lean_obj_tag(v___x_4296_) == 0)
{
lean_object* v_a_4297_; lean_object* v___x_4298_; 
v_a_4297_ = lean_ctor_get(v___x_4296_, 0);
lean_inc(v_a_4297_);
lean_dec_ref_known(v___x_4296_, 1);
v___x_4298_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_4281_, v_decl_4283_, v___x_4293_, v_a_4295_, v_a_4297_, v_a_4286_);
return v___x_4298_;
}
else
{
lean_object* v_a_4299_; lean_object* v___x_4301_; uint8_t v_isShared_4302_; uint8_t v_isSharedCheck_4306_; 
lean_dec(v_a_4295_);
lean_dec_ref(v___x_4293_);
lean_dec_ref(v_decl_4283_);
v_a_4299_ = lean_ctor_get(v___x_4296_, 0);
v_isSharedCheck_4306_ = !lean_is_exclusive(v___x_4296_);
if (v_isSharedCheck_4306_ == 0)
{
v___x_4301_ = v___x_4296_;
v_isShared_4302_ = v_isSharedCheck_4306_;
goto v_resetjp_4300_;
}
else
{
lean_inc(v_a_4299_);
lean_dec(v___x_4296_);
v___x_4301_ = lean_box(0);
v_isShared_4302_ = v_isSharedCheck_4306_;
goto v_resetjp_4300_;
}
v_resetjp_4300_:
{
lean_object* v___x_4304_; 
if (v_isShared_4302_ == 0)
{
v___x_4304_ = v___x_4301_;
goto v_reusejp_4303_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v_a_4299_);
v___x_4304_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4303_;
}
v_reusejp_4303_:
{
return v___x_4304_;
}
}
}
}
else
{
lean_object* v_a_4307_; lean_object* v___x_4309_; uint8_t v_isShared_4310_; uint8_t v_isSharedCheck_4314_; 
lean_dec_ref(v___x_4293_);
lean_dec_ref(v_decl_4283_);
v_a_4307_ = lean_ctor_get(v___x_4294_, 0);
v_isSharedCheck_4314_ = !lean_is_exclusive(v___x_4294_);
if (v_isSharedCheck_4314_ == 0)
{
v___x_4309_ = v___x_4294_;
v_isShared_4310_ = v_isSharedCheck_4314_;
goto v_resetjp_4308_;
}
else
{
lean_inc(v_a_4307_);
lean_dec(v___x_4294_);
v___x_4309_ = lean_box(0);
v_isShared_4310_ = v_isSharedCheck_4314_;
goto v_resetjp_4308_;
}
v_resetjp_4308_:
{
lean_object* v___x_4312_; 
if (v_isShared_4310_ == 0)
{
v___x_4312_ = v___x_4309_;
goto v_reusejp_4311_;
}
else
{
lean_object* v_reuseFailAlloc_4313_; 
v_reuseFailAlloc_4313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4313_, 0, v_a_4307_);
v___x_4312_ = v_reuseFailAlloc_4313_;
goto v_reusejp_4311_;
}
v_reusejp_4311_:
{
return v___x_4312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDeclImp___boxed(lean_object* v_pu_4315_, lean_object* v_t_4316_, lean_object* v_decl_4317_, lean_object* v_a_4318_, lean_object* v_a_4319_, lean_object* v_a_4320_, lean_object* v_a_4321_, lean_object* v_a_4322_, lean_object* v_a_4323_){
_start:
{
uint8_t v_pu_boxed_4324_; uint8_t v_t_boxed_4325_; lean_object* v_res_4326_; 
v_pu_boxed_4324_ = lean_unbox(v_pu_4315_);
v_t_boxed_4325_ = lean_unbox(v_t_4316_);
v_res_4326_ = l_Lean_Compiler_LCNF_normFunDeclImp(v_pu_boxed_4324_, v_t_boxed_4325_, v_decl_4317_, v_a_4318_, v_a_4319_, v_a_4320_, v_a_4321_, v_a_4322_);
lean_dec(v_a_4322_);
lean_dec_ref(v_a_4321_);
lean_dec(v_a_4320_);
lean_dec_ref(v_a_4319_);
lean_dec_ref(v_a_4318_);
return v_res_4326_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4___boxed(lean_object* v_pu_4327_, lean_object* v_t_4328_, lean_object* v_i_4329_, lean_object* v_as_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_, lean_object* v___y_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_){
_start:
{
uint8_t v_pu_boxed_4337_; uint8_t v_t_boxed_4338_; lean_object* v_res_4339_; 
v_pu_boxed_4337_ = lean_unbox(v_pu_4327_);
v_t_boxed_4338_ = lean_unbox(v_t_4328_);
v_res_4339_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(v_pu_boxed_4337_, v_t_boxed_4338_, v_i_4329_, v_as_4330_, v___y_4331_, v___y_4332_, v___y_4333_, v___y_4334_, v___y_4335_);
lean_dec(v___y_4335_);
lean_dec_ref(v___y_4334_);
lean_dec(v___y_4333_);
lean_dec_ref(v___y_4332_);
lean_dec_ref(v___y_4331_);
return v_res_4339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCodeImp___boxed(lean_object* v_pu_4340_, lean_object* v_t_4341_, lean_object* v_code_4342_, lean_object* v_a_4343_, lean_object* v_a_4344_, lean_object* v_a_4345_, lean_object* v_a_4346_, lean_object* v_a_4347_, lean_object* v_a_4348_){
_start:
{
uint8_t v_pu_boxed_4349_; uint8_t v_t_boxed_4350_; lean_object* v_res_4351_; 
v_pu_boxed_4349_ = lean_unbox(v_pu_4340_);
v_t_boxed_4350_ = lean_unbox(v_t_4341_);
v_res_4351_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_boxed_4349_, v_t_boxed_4350_, v_code_4342_, v_a_4343_, v_a_4344_, v_a_4345_, v_a_4346_, v_a_4347_);
lean_dec(v_a_4347_);
lean_dec_ref(v_a_4346_);
lean_dec(v_a_4345_);
lean_dec_ref(v_a_4344_);
lean_dec_ref(v_a_4343_);
return v_res_4351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2(uint8_t v_pu_4352_, uint8_t v_t_4353_, uint8_t v_pu_4354_, uint8_t v_t_4355_, lean_object* v_decl_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_){
_start:
{
lean_object* v___x_4363_; 
v___x_4363_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(v_pu_4354_, v_t_4355_, v_decl_4356_, v___y_4357_, v___y_4359_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___boxed(lean_object* v_pu_4364_, lean_object* v_t_4365_, lean_object* v_pu_4366_, lean_object* v_t_4367_, lean_object* v_decl_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_){
_start:
{
uint8_t v_pu_boxed_4375_; uint8_t v_t_boxed_4376_; uint8_t v_pu_boxed_4377_; uint8_t v_t_boxed_4378_; lean_object* v_res_4379_; 
v_pu_boxed_4375_ = lean_unbox(v_pu_4364_);
v_t_boxed_4376_ = lean_unbox(v_t_4365_);
v_pu_boxed_4377_ = lean_unbox(v_pu_4366_);
v_t_boxed_4378_ = lean_unbox(v_t_4367_);
v_res_4379_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2(v_pu_boxed_4375_, v_t_boxed_4376_, v_pu_boxed_4377_, v_t_boxed_4378_, v_decl_4368_, v___y_4369_, v___y_4370_, v___y_4371_, v___y_4372_, v___y_4373_);
lean_dec(v___y_4373_);
lean_dec_ref(v___y_4372_);
lean_dec(v___y_4371_);
lean_dec_ref(v___y_4370_);
lean_dec_ref(v___y_4369_);
return v_res_4379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3(uint8_t v_pu_4380_, uint8_t v_t_4381_, uint8_t v_pu_4382_, uint8_t v_t_4383_, lean_object* v_args_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_){
_start:
{
lean_object* v___x_4391_; 
v___x_4391_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_4382_, v_t_4383_, v_args_4384_, v___y_4385_);
return v___x_4391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___boxed(lean_object* v_pu_4392_, lean_object* v_t_4393_, lean_object* v_pu_4394_, lean_object* v_t_4395_, lean_object* v_args_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_){
_start:
{
uint8_t v_pu_boxed_4403_; uint8_t v_t_boxed_4404_; uint8_t v_pu_boxed_4405_; uint8_t v_t_boxed_4406_; lean_object* v_res_4407_; 
v_pu_boxed_4403_ = lean_unbox(v_pu_4392_);
v_t_boxed_4404_ = lean_unbox(v_t_4393_);
v_pu_boxed_4405_ = lean_unbox(v_pu_4394_);
v_t_boxed_4406_ = lean_unbox(v_t_4395_);
v_res_4407_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3(v_pu_boxed_4403_, v_t_boxed_4404_, v_pu_boxed_4405_, v_t_boxed_4406_, v_args_4396_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_, v___y_4401_);
lean_dec(v___y_4401_);
lean_dec_ref(v___y_4400_);
lean_dec(v___y_4399_);
lean_dec_ref(v___y_4398_);
lean_dec_ref(v___y_4397_);
return v_res_4407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0(uint8_t v_pu_4408_, uint8_t v_t_4409_, uint8_t v_pu_4410_, uint8_t v_t_4411_, lean_object* v_ps_4412_, lean_object* v___y_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_){
_start:
{
lean_object* v___x_4419_; 
v___x_4419_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_4410_, v_t_4411_, v_ps_4412_, v___y_4413_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_);
return v___x_4419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___boxed(lean_object* v_pu_4420_, lean_object* v_t_4421_, lean_object* v_pu_4422_, lean_object* v_t_4423_, lean_object* v_ps_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_, lean_object* v___y_4429_, lean_object* v___y_4430_){
_start:
{
uint8_t v_pu_boxed_4431_; uint8_t v_t_boxed_4432_; uint8_t v_pu_boxed_4433_; uint8_t v_t_boxed_4434_; lean_object* v_res_4435_; 
v_pu_boxed_4431_ = lean_unbox(v_pu_4420_);
v_t_boxed_4432_ = lean_unbox(v_t_4421_);
v_pu_boxed_4433_ = lean_unbox(v_pu_4422_);
v_t_boxed_4434_ = lean_unbox(v_t_4423_);
v_res_4435_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0(v_pu_boxed_4431_, v_t_boxed_4432_, v_pu_boxed_4433_, v_t_boxed_4434_, v_ps_4424_, v___y_4425_, v___y_4426_, v___y_4427_, v___y_4428_, v___y_4429_);
lean_dec(v___y_4429_);
lean_dec_ref(v___y_4428_);
lean_dec(v___y_4427_);
lean_dec_ref(v___y_4426_);
lean_dec_ref(v___y_4425_);
return v_res_4435_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0(uint8_t v_pu_4436_, uint8_t v_t_4437_, lean_object* v_i_4438_, lean_object* v_as_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_){
_start:
{
lean_object* v___x_4446_; 
v___x_4446_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(v_pu_4436_, v_t_4437_, v_i_4438_, v_as_4439_, v___y_4440_, v___y_4442_);
return v___x_4446_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___boxed(lean_object* v_pu_4447_, lean_object* v_t_4448_, lean_object* v_i_4449_, lean_object* v_as_4450_, lean_object* v___y_4451_, lean_object* v___y_4452_, lean_object* v___y_4453_, lean_object* v___y_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_){
_start:
{
uint8_t v_pu_boxed_4457_; uint8_t v_t_boxed_4458_; lean_object* v_res_4459_; 
v_pu_boxed_4457_ = lean_unbox(v_pu_4447_);
v_t_boxed_4458_ = lean_unbox(v_t_4448_);
v_res_4459_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0(v_pu_boxed_4457_, v_t_boxed_4458_, v_i_4449_, v_as_4450_, v___y_4451_, v___y_4452_, v___y_4453_, v___y_4454_, v___y_4455_);
lean_dec(v___y_4455_);
lean_dec_ref(v___y_4454_);
lean_dec(v___y_4453_);
lean_dec_ref(v___y_4452_);
lean_dec_ref(v___y_4451_);
return v_res_4459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0(uint8_t v_pu_4460_, uint8_t v_t_4461_, lean_object* v_decl_4462_, lean_object* v_inst_4463_, lean_object* v_____do__lift_4464_){
_start:
{
lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4468_; 
v___x_4465_ = lean_box(v_pu_4460_);
v___x_4466_ = lean_box(v_t_4461_);
v___x_4467_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFunDeclImp___boxed), 9, 4);
lean_closure_set(v___x_4467_, 0, v___x_4465_);
lean_closure_set(v___x_4467_, 1, v___x_4466_);
lean_closure_set(v___x_4467_, 2, v_decl_4462_);
lean_closure_set(v___x_4467_, 3, v_____do__lift_4464_);
v___x_4468_ = lean_apply_2(v_inst_4463_, lean_box(0), v___x_4467_);
return v___x_4468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed(lean_object* v_pu_4469_, lean_object* v_t_4470_, lean_object* v_decl_4471_, lean_object* v_inst_4472_, lean_object* v_____do__lift_4473_){
_start:
{
uint8_t v_pu_boxed_4474_; uint8_t v_t_boxed_4475_; lean_object* v_res_4476_; 
v_pu_boxed_4474_ = lean_unbox(v_pu_4469_);
v_t_boxed_4475_ = lean_unbox(v_t_4470_);
v_res_4476_ = l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0(v_pu_boxed_4474_, v_t_boxed_4475_, v_decl_4471_, v_inst_4472_, v_____do__lift_4473_);
return v_res_4476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg(uint8_t v_pu_4477_, uint8_t v_t_4478_, lean_object* v_inst_4479_, lean_object* v_inst_4480_, lean_object* v_inst_4481_, lean_object* v_decl_4482_){
_start:
{
lean_object* v_toBind_4483_; lean_object* v___x_4484_; lean_object* v___x_4485_; lean_object* v___f_4486_; lean_object* v___x_4487_; 
v_toBind_4483_ = lean_ctor_get(v_inst_4480_, 1);
lean_inc(v_toBind_4483_);
lean_dec_ref(v_inst_4480_);
v___x_4484_ = lean_box(v_pu_4477_);
v___x_4485_ = lean_box(v_t_4478_);
v___f_4486_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4486_, 0, v___x_4484_);
lean_closure_set(v___f_4486_, 1, v___x_4485_);
lean_closure_set(v___f_4486_, 2, v_decl_4482_);
lean_closure_set(v___f_4486_, 3, v_inst_4479_);
v___x_4487_ = lean_apply_4(v_toBind_4483_, lean_box(0), lean_box(0), v_inst_4481_, v___f_4486_);
return v___x_4487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___boxed(lean_object* v_pu_4488_, lean_object* v_t_4489_, lean_object* v_inst_4490_, lean_object* v_inst_4491_, lean_object* v_inst_4492_, lean_object* v_decl_4493_){
_start:
{
uint8_t v_pu_boxed_4494_; uint8_t v_t_boxed_4495_; lean_object* v_res_4496_; 
v_pu_boxed_4494_ = lean_unbox(v_pu_4488_);
v_t_boxed_4495_ = lean_unbox(v_t_4489_);
v_res_4496_ = l_Lean_Compiler_LCNF_normFunDecl___redArg(v_pu_boxed_4494_, v_t_boxed_4495_, v_inst_4490_, v_inst_4491_, v_inst_4492_, v_decl_4493_);
return v_res_4496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl(lean_object* v_m_4497_, uint8_t v_pu_4498_, uint8_t v_t_4499_, lean_object* v_inst_4500_, lean_object* v_inst_4501_, lean_object* v_inst_4502_, lean_object* v_decl_4503_){
_start:
{
lean_object* v_toBind_4504_; lean_object* v___x_4505_; lean_object* v___x_4506_; lean_object* v___f_4507_; lean_object* v___x_4508_; 
v_toBind_4504_ = lean_ctor_get(v_inst_4501_, 1);
lean_inc(v_toBind_4504_);
lean_dec_ref(v_inst_4501_);
v___x_4505_ = lean_box(v_pu_4498_);
v___x_4506_ = lean_box(v_t_4499_);
v___f_4507_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4507_, 0, v___x_4505_);
lean_closure_set(v___f_4507_, 1, v___x_4506_);
lean_closure_set(v___f_4507_, 2, v_decl_4503_);
lean_closure_set(v___f_4507_, 3, v_inst_4500_);
v___x_4508_ = lean_apply_4(v_toBind_4504_, lean_box(0), lean_box(0), v_inst_4502_, v___f_4507_);
return v___x_4508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___boxed(lean_object* v_m_4509_, lean_object* v_pu_4510_, lean_object* v_t_4511_, lean_object* v_inst_4512_, lean_object* v_inst_4513_, lean_object* v_inst_4514_, lean_object* v_decl_4515_){
_start:
{
uint8_t v_pu_boxed_4516_; uint8_t v_t_boxed_4517_; lean_object* v_res_4518_; 
v_pu_boxed_4516_ = lean_unbox(v_pu_4510_);
v_t_boxed_4517_ = lean_unbox(v_t_4511_);
v_res_4518_ = l_Lean_Compiler_LCNF_normFunDecl(v_m_4509_, v_pu_boxed_4516_, v_t_boxed_4517_, v_inst_4512_, v_inst_4513_, v_inst_4514_, v_decl_4515_);
return v_res_4518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___lam__0(uint8_t v_pu_4519_, uint8_t v_t_4520_, lean_object* v_code_4521_, lean_object* v_inst_4522_, lean_object* v_____do__lift_4523_){
_start:
{
lean_object* v___x_4524_; lean_object* v___x_4525_; lean_object* v___x_4526_; lean_object* v___x_4527_; 
v___x_4524_ = lean_box(v_pu_4519_);
v___x_4525_ = lean_box(v_t_4520_);
v___x_4526_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normCodeImp___boxed), 9, 4);
lean_closure_set(v___x_4526_, 0, v___x_4524_);
lean_closure_set(v___x_4526_, 1, v___x_4525_);
lean_closure_set(v___x_4526_, 2, v_code_4521_);
lean_closure_set(v___x_4526_, 3, v_____do__lift_4523_);
v___x_4527_ = lean_apply_2(v_inst_4522_, lean_box(0), v___x_4526_);
return v___x_4527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed(lean_object* v_pu_4528_, lean_object* v_t_4529_, lean_object* v_code_4530_, lean_object* v_inst_4531_, lean_object* v_____do__lift_4532_){
_start:
{
uint8_t v_pu_boxed_4533_; uint8_t v_t_boxed_4534_; lean_object* v_res_4535_; 
v_pu_boxed_4533_ = lean_unbox(v_pu_4528_);
v_t_boxed_4534_ = lean_unbox(v_t_4529_);
v_res_4535_ = l_Lean_Compiler_LCNF_normCode___redArg___lam__0(v_pu_boxed_4533_, v_t_boxed_4534_, v_code_4530_, v_inst_4531_, v_____do__lift_4532_);
return v_res_4535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg(uint8_t v_pu_4536_, uint8_t v_t_4537_, lean_object* v_inst_4538_, lean_object* v_inst_4539_, lean_object* v_inst_4540_, lean_object* v_code_4541_){
_start:
{
lean_object* v_toBind_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; lean_object* v___f_4545_; lean_object* v___x_4546_; 
v_toBind_4542_ = lean_ctor_get(v_inst_4539_, 1);
lean_inc(v_toBind_4542_);
lean_dec_ref(v_inst_4539_);
v___x_4543_ = lean_box(v_pu_4536_);
v___x_4544_ = lean_box(v_t_4537_);
v___f_4545_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4545_, 0, v___x_4543_);
lean_closure_set(v___f_4545_, 1, v___x_4544_);
lean_closure_set(v___f_4545_, 2, v_code_4541_);
lean_closure_set(v___f_4545_, 3, v_inst_4538_);
v___x_4546_ = lean_apply_4(v_toBind_4542_, lean_box(0), lean_box(0), v_inst_4540_, v___f_4545_);
return v___x_4546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___boxed(lean_object* v_pu_4547_, lean_object* v_t_4548_, lean_object* v_inst_4549_, lean_object* v_inst_4550_, lean_object* v_inst_4551_, lean_object* v_code_4552_){
_start:
{
uint8_t v_pu_boxed_4553_; uint8_t v_t_boxed_4554_; lean_object* v_res_4555_; 
v_pu_boxed_4553_ = lean_unbox(v_pu_4547_);
v_t_boxed_4554_ = lean_unbox(v_t_4548_);
v_res_4555_ = l_Lean_Compiler_LCNF_normCode___redArg(v_pu_boxed_4553_, v_t_boxed_4554_, v_inst_4549_, v_inst_4550_, v_inst_4551_, v_code_4552_);
return v_res_4555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode(lean_object* v_m_4556_, uint8_t v_pu_4557_, uint8_t v_t_4558_, lean_object* v_inst_4559_, lean_object* v_inst_4560_, lean_object* v_inst_4561_, lean_object* v_code_4562_){
_start:
{
lean_object* v_toBind_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___f_4566_; lean_object* v___x_4567_; 
v_toBind_4563_ = lean_ctor_get(v_inst_4560_, 1);
lean_inc(v_toBind_4563_);
lean_dec_ref(v_inst_4560_);
v___x_4564_ = lean_box(v_pu_4557_);
v___x_4565_ = lean_box(v_t_4558_);
v___f_4566_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4566_, 0, v___x_4564_);
lean_closure_set(v___f_4566_, 1, v___x_4565_);
lean_closure_set(v___f_4566_, 2, v_code_4562_);
lean_closure_set(v___f_4566_, 3, v_inst_4559_);
v___x_4567_ = lean_apply_4(v_toBind_4563_, lean_box(0), lean_box(0), v_inst_4561_, v___f_4566_);
return v___x_4567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___boxed(lean_object* v_m_4568_, lean_object* v_pu_4569_, lean_object* v_t_4570_, lean_object* v_inst_4571_, lean_object* v_inst_4572_, lean_object* v_inst_4573_, lean_object* v_code_4574_){
_start:
{
uint8_t v_pu_boxed_4575_; uint8_t v_t_boxed_4576_; lean_object* v_res_4577_; 
v_pu_boxed_4575_ = lean_unbox(v_pu_4569_);
v_t_boxed_4576_ = lean_unbox(v_t_4570_);
v_res_4577_ = l_Lean_Compiler_LCNF_normCode(v_m_4568_, v_pu_boxed_4575_, v_t_boxed_4576_, v_inst_4571_, v_inst_4572_, v_inst_4573_, v_code_4574_);
return v_res_4577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___redArg(uint8_t v_pu_4578_, lean_object* v_e_4579_, lean_object* v_s_4580_, uint8_t v_translator_4581_){
_start:
{
lean_object* v___x_4583_; lean_object* v___x_4584_; 
v___x_4583_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_4578_, v_s_4580_, v_translator_4581_, v_e_4579_);
v___x_4584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4584_, 0, v___x_4583_);
return v___x_4584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___redArg___boxed(lean_object* v_pu_4585_, lean_object* v_e_4586_, lean_object* v_s_4587_, lean_object* v_translator_4588_, lean_object* v_a_4589_){
_start:
{
uint8_t v_pu_boxed_4590_; uint8_t v_translator_boxed_4591_; lean_object* v_res_4592_; 
v_pu_boxed_4590_ = lean_unbox(v_pu_4585_);
v_translator_boxed_4591_ = lean_unbox(v_translator_4588_);
v_res_4592_ = l_Lean_Compiler_LCNF_replaceExprFVars___redArg(v_pu_boxed_4590_, v_e_4586_, v_s_4587_, v_translator_boxed_4591_);
lean_dec_ref(v_s_4587_);
return v_res_4592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars(uint8_t v_pu_4593_, lean_object* v_e_4594_, lean_object* v_s_4595_, uint8_t v_translator_4596_, lean_object* v_a_4597_, lean_object* v_a_4598_, lean_object* v_a_4599_, lean_object* v_a_4600_){
_start:
{
lean_object* v___x_4602_; 
v___x_4602_ = l_Lean_Compiler_LCNF_replaceExprFVars___redArg(v_pu_4593_, v_e_4594_, v_s_4595_, v_translator_4596_);
return v___x_4602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___boxed(lean_object* v_pu_4603_, lean_object* v_e_4604_, lean_object* v_s_4605_, lean_object* v_translator_4606_, lean_object* v_a_4607_, lean_object* v_a_4608_, lean_object* v_a_4609_, lean_object* v_a_4610_, lean_object* v_a_4611_){
_start:
{
uint8_t v_pu_boxed_4612_; uint8_t v_translator_boxed_4613_; lean_object* v_res_4614_; 
v_pu_boxed_4612_ = lean_unbox(v_pu_4603_);
v_translator_boxed_4613_ = lean_unbox(v_translator_4606_);
v_res_4614_ = l_Lean_Compiler_LCNF_replaceExprFVars(v_pu_boxed_4612_, v_e_4604_, v_s_4605_, v_translator_boxed_4613_, v_a_4607_, v_a_4608_, v_a_4609_, v_a_4610_);
lean_dec(v_a_4610_);
lean_dec_ref(v_a_4609_);
lean_dec(v_a_4608_);
lean_dec_ref(v_a_4607_);
lean_dec_ref(v_s_4605_);
return v_res_4614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceFVars(uint8_t v_pu_4615_, lean_object* v_code_4616_, lean_object* v_s_4617_, uint8_t v_translator_4618_, lean_object* v_a_4619_, lean_object* v_a_4620_, lean_object* v_a_4621_, lean_object* v_a_4622_){
_start:
{
lean_object* v___x_4624_; 
v___x_4624_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_4615_, v_translator_4618_, v_code_4616_, v_s_4617_, v_a_4619_, v_a_4620_, v_a_4621_, v_a_4622_);
return v___x_4624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceFVars___boxed(lean_object* v_pu_4625_, lean_object* v_code_4626_, lean_object* v_s_4627_, lean_object* v_translator_4628_, lean_object* v_a_4629_, lean_object* v_a_4630_, lean_object* v_a_4631_, lean_object* v_a_4632_, lean_object* v_a_4633_){
_start:
{
uint8_t v_pu_boxed_4634_; uint8_t v_translator_boxed_4635_; lean_object* v_res_4636_; 
v_pu_boxed_4634_ = lean_unbox(v_pu_4625_);
v_translator_boxed_4635_ = lean_unbox(v_translator_4628_);
v_res_4636_ = l_Lean_Compiler_LCNF_replaceFVars(v_pu_boxed_4634_, v_code_4626_, v_s_4627_, v_translator_boxed_4635_, v_a_4629_, v_a_4630_, v_a_4631_, v_a_4632_);
lean_dec(v_a_4632_);
lean_dec_ref(v_a_4631_);
lean_dec(v_a_4630_);
lean_dec_ref(v_a_4629_);
lean_dec_ref(v_s_4627_);
return v_res_4636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg(lean_object* v_a_4640_){
_start:
{
lean_object* v___x_4642_; lean_object* v___x_4643_; 
v___x_4642_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__1));
v___x_4643_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_4642_, v_a_4640_);
return v___x_4643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg___boxed(lean_object* v_a_4644_, lean_object* v_a_4645_){
_start:
{
lean_object* v_res_4646_; 
v_res_4646_ = l_Lean_Compiler_LCNF_mkFreshJpName___redArg(v_a_4644_);
lean_dec(v_a_4644_);
return v_res_4646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName(lean_object* v_a_4647_, lean_object* v_a_4648_, lean_object* v_a_4649_, lean_object* v_a_4650_){
_start:
{
lean_object* v___x_4652_; 
v___x_4652_ = l_Lean_Compiler_LCNF_mkFreshJpName___redArg(v_a_4648_);
return v___x_4652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___boxed(lean_object* v_a_4653_, lean_object* v_a_4654_, lean_object* v_a_4655_, lean_object* v_a_4656_, lean_object* v_a_4657_){
_start:
{
lean_object* v_res_4658_; 
v_res_4658_ = l_Lean_Compiler_LCNF_mkFreshJpName(v_a_4653_, v_a_4654_, v_a_4655_, v_a_4656_);
lean_dec(v_a_4656_);
lean_dec_ref(v_a_4655_);
lean_dec(v_a_4654_);
lean_dec_ref(v_a_4653_);
return v_res_4658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxParam(uint8_t v_pu_4659_, lean_object* v_type_4660_, uint8_t v_borrow_4661_, lean_object* v_a_4662_, lean_object* v_a_4663_, lean_object* v_a_4664_, lean_object* v_a_4665_){
_start:
{
lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v_a_4669_; lean_object* v___x_4670_; 
v___x_4667_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkParam___closed__1));
v___x_4668_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_4667_, v_a_4663_);
v_a_4669_ = lean_ctor_get(v___x_4668_, 0);
lean_inc(v_a_4669_);
lean_dec_ref(v___x_4668_);
v___x_4670_ = l_Lean_Compiler_LCNF_mkParam(v_pu_4659_, v_a_4669_, v_type_4660_, v_borrow_4661_, v_a_4662_, v_a_4663_, v_a_4664_, v_a_4665_);
return v___x_4670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxParam___boxed(lean_object* v_pu_4671_, lean_object* v_type_4672_, lean_object* v_borrow_4673_, lean_object* v_a_4674_, lean_object* v_a_4675_, lean_object* v_a_4676_, lean_object* v_a_4677_, lean_object* v_a_4678_){
_start:
{
uint8_t v_pu_boxed_4679_; uint8_t v_borrow_boxed_4680_; lean_object* v_res_4681_; 
v_pu_boxed_4679_ = lean_unbox(v_pu_4671_);
v_borrow_boxed_4680_ = lean_unbox(v_borrow_4673_);
v_res_4681_ = l_Lean_Compiler_LCNF_mkAuxParam(v_pu_boxed_4679_, v_type_4672_, v_borrow_boxed_4680_, v_a_4674_, v_a_4675_, v_a_4676_, v_a_4677_);
lean_dec(v_a_4677_);
lean_dec_ref(v_a_4676_);
lean_dec(v_a_4675_);
lean_dec_ref(v_a_4674_);
return v_res_4681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___redArg(lean_object* v_a_4682_){
_start:
{
lean_object* v_config_4684_; lean_object* v___x_4685_; 
v_config_4684_ = lean_ctor_get(v_a_4682_, 0);
lean_inc_ref(v_config_4684_);
v___x_4685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4685_, 0, v_config_4684_);
return v___x_4685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___redArg___boxed(lean_object* v_a_4686_, lean_object* v_a_4687_){
_start:
{
lean_object* v_res_4688_; 
v_res_4688_ = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_4686_);
lean_dec_ref(v_a_4686_);
return v_res_4688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig(lean_object* v_a_4689_, lean_object* v_a_4690_, lean_object* v_a_4691_, lean_object* v_a_4692_){
_start:
{
lean_object* v___x_4694_; 
v___x_4694_ = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_4689_);
return v___x_4694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___boxed(lean_object* v_a_4695_, lean_object* v_a_4696_, lean_object* v_a_4697_, lean_object* v_a_4698_, lean_object* v_a_4699_){
_start:
{
lean_object* v_res_4700_; 
v_res_4700_ = l_Lean_Compiler_LCNF_getConfig(v_a_4695_, v_a_4696_, v_a_4697_, v_a_4698_);
lean_dec(v_a_4698_);
lean_dec_ref(v_a_4697_);
lean_dec(v_a_4696_);
lean_dec_ref(v_a_4695_);
return v_res_4700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___redArg(lean_object* v_x_4701_, lean_object* v_s_4702_, uint8_t v_phase_4703_, lean_object* v_a_4704_, lean_object* v_a_4705_){
_start:
{
lean_object* v___x_4707_; lean_object* v___x_4708_; lean_object* v___x_4709_; lean_object* v___x_4710_; lean_object* v___x_4711_; 
v___x_4707_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4704_);
v___x_4708_ = l_Lean_Compiler_LCNF_toConfigOptions(v___x_4707_);
lean_dec_ref(v___x_4707_);
v___x_4709_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4709_, 0, v___x_4708_);
lean_ctor_set_uint8(v___x_4709_, sizeof(void*)*1, v_phase_4703_);
v___x_4710_ = lean_st_mk_ref(v_s_4702_);
lean_inc(v_a_4705_);
lean_inc_ref(v_a_4704_);
lean_inc(v___x_4710_);
v___x_4711_ = lean_apply_5(v_x_4701_, v___x_4709_, v___x_4710_, v_a_4704_, v_a_4705_, lean_box(0));
if (lean_obj_tag(v___x_4711_) == 0)
{
lean_object* v_a_4712_; lean_object* v___x_4714_; uint8_t v_isShared_4715_; uint8_t v_isSharedCheck_4720_; 
v_a_4712_ = lean_ctor_get(v___x_4711_, 0);
v_isSharedCheck_4720_ = !lean_is_exclusive(v___x_4711_);
if (v_isSharedCheck_4720_ == 0)
{
v___x_4714_ = v___x_4711_;
v_isShared_4715_ = v_isSharedCheck_4720_;
goto v_resetjp_4713_;
}
else
{
lean_inc(v_a_4712_);
lean_dec(v___x_4711_);
v___x_4714_ = lean_box(0);
v_isShared_4715_ = v_isSharedCheck_4720_;
goto v_resetjp_4713_;
}
v_resetjp_4713_:
{
lean_object* v___x_4716_; lean_object* v___x_4718_; 
v___x_4716_ = lean_st_ref_get(v___x_4710_);
lean_dec(v___x_4710_);
lean_dec(v___x_4716_);
if (v_isShared_4715_ == 0)
{
v___x_4718_ = v___x_4714_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4719_; 
v_reuseFailAlloc_4719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4719_, 0, v_a_4712_);
v___x_4718_ = v_reuseFailAlloc_4719_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
return v___x_4718_;
}
}
}
else
{
lean_dec(v___x_4710_);
return v___x_4711_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___redArg___boxed(lean_object* v_x_4721_, lean_object* v_s_4722_, lean_object* v_phase_4723_, lean_object* v_a_4724_, lean_object* v_a_4725_, lean_object* v_a_4726_){
_start:
{
uint8_t v_phase_boxed_4727_; lean_object* v_res_4728_; 
v_phase_boxed_4727_ = lean_unbox(v_phase_4723_);
v_res_4728_ = l_Lean_Compiler_LCNF_CompilerM_run___redArg(v_x_4721_, v_s_4722_, v_phase_boxed_4727_, v_a_4724_, v_a_4725_);
lean_dec(v_a_4725_);
lean_dec_ref(v_a_4724_);
return v_res_4728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run(lean_object* v_00_u03b1_4729_, lean_object* v_x_4730_, lean_object* v_s_4731_, uint8_t v_phase_4732_, lean_object* v_a_4733_, lean_object* v_a_4734_){
_start:
{
lean_object* v___x_4736_; 
v___x_4736_ = l_Lean_Compiler_LCNF_CompilerM_run___redArg(v_x_4730_, v_s_4731_, v_phase_4732_, v_a_4733_, v_a_4734_);
return v___x_4736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___boxed(lean_object* v_00_u03b1_4737_, lean_object* v_x_4738_, lean_object* v_s_4739_, lean_object* v_phase_4740_, lean_object* v_a_4741_, lean_object* v_a_4742_, lean_object* v_a_4743_){
_start:
{
uint8_t v_phase_boxed_4744_; lean_object* v_res_4745_; 
v_phase_boxed_4744_ = lean_unbox(v_phase_4740_);
v_res_4745_ = l_Lean_Compiler_LCNF_CompilerM_run(v_00_u03b1_4737_, v_x_4738_, v_s_4739_, v_phase_boxed_4744_, v_a_4741_, v_a_4742_);
lean_dec(v_a_4742_);
lean_dec_ref(v_a_4741_);
return v_res_4745_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_4746_; 
v___x_4746_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_4746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg(){
_start:
{
lean_object* v___x_4748_; 
v___x_4748_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___boxed(lean_object* v___dummy_4749_){
_start:
{
lean_object* v_res_4750_; 
v_res_4750_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg();
return v_res_4750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default(lean_object* v_00_u03b1_4751_, lean_object* v_00_u03b2_4752_, lean_object* v_inst_4753_, lean_object* v_inst_4754_){
_start:
{
lean_object* v___x_4755_; 
v___x_4755_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___boxed(lean_object* v_00_u03b1_4756_, lean_object* v_00_u03b2_4757_, lean_object* v_inst_4758_, lean_object* v_inst_4759_){
_start:
{
lean_object* v_res_4760_; 
v_res_4760_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default(v_00_u03b1_4756_, v_00_u03b2_4757_, v_inst_4758_, v_inst_4759_);
lean_dec_ref(v_inst_4759_);
lean_dec_ref(v_inst_4758_);
return v_res_4760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg(){
_start:
{
lean_object* v___x_4762_; 
v___x_4762_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg___boxed(lean_object* v___dummy_4763_){
_start:
{
lean_object* v_res_4764_; 
v_res_4764_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg();
return v_res_4764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension(lean_object* v_a_4765_, lean_object* v_a_4766_, lean_object* v_a_4767_, lean_object* v_a_4768_){
_start:
{
lean_object* v___x_4769_; 
v___x_4769_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___boxed(lean_object* v_a_4770_, lean_object* v_a_4771_, lean_object* v_a_4772_, lean_object* v_a_4773_){
_start:
{
lean_object* v_res_4774_; 
v_res_4774_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension(v_a_4770_, v_a_4771_, v_a_4772_, v_a_4773_);
lean_dec_ref(v_a_4773_);
lean_dec_ref(v_a_4772_);
return v_res_4774_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4778_; lean_object* v___x_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; 
v___x_4778_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__2));
v___x_4779_ = lean_unsigned_to_nat(14u);
v___x_4780_ = lean_unsigned_to_nat(178u);
v___x_4781_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__1));
v___x_4782_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__0));
v___x_4783_ = l_mkPanicMessageWithDecl(v___x_4782_, v___x_4781_, v___x_4780_, v___x_4779_, v___x_4778_);
return v___x_4783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0(lean_object* v_inst_4784_, lean_object* v_inst_4785_, lean_object* v_snd_4786_, lean_object* v_inst_4787_, lean_object* v_s_4788_, lean_object* v_e_4789_){
_start:
{
lean_object* v_fst_4790_; lean_object* v_snd_4791_; lean_object* v___x_4793_; uint8_t v_isShared_4794_; uint8_t v_isSharedCheck_4806_; 
v_fst_4790_ = lean_ctor_get(v_s_4788_, 0);
v_snd_4791_ = lean_ctor_get(v_s_4788_, 1);
v_isSharedCheck_4806_ = !lean_is_exclusive(v_s_4788_);
if (v_isSharedCheck_4806_ == 0)
{
v___x_4793_ = v_s_4788_;
v_isShared_4794_ = v_isSharedCheck_4806_;
goto v_resetjp_4792_;
}
else
{
lean_inc(v_snd_4791_);
lean_inc(v_fst_4790_);
lean_dec(v_s_4788_);
v___x_4793_ = lean_box(0);
v_isShared_4794_ = v_isSharedCheck_4806_;
goto v_resetjp_4792_;
}
v_resetjp_4792_:
{
lean_object* v___x_4795_; lean_object* v___y_4797_; lean_object* v___x_4802_; 
lean_inc_n(v_e_4789_, 2);
v___x_4795_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4795_, 0, v_e_4789_);
lean_ctor_set(v___x_4795_, 1, v_fst_4790_);
lean_inc_ref(v_inst_4785_);
lean_inc_ref(v_inst_4784_);
v___x_4802_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_4784_, v_inst_4785_, v_snd_4786_, v_e_4789_);
if (lean_obj_tag(v___x_4802_) == 0)
{
lean_object* v___x_4803_; lean_object* v___x_4804_; 
v___x_4803_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3);
v___x_4804_ = l_panic___redArg(v_inst_4787_, v___x_4803_);
v___y_4797_ = v___x_4804_;
goto v___jp_4796_;
}
else
{
lean_object* v_val_4805_; 
v_val_4805_ = lean_ctor_get(v___x_4802_, 0);
lean_inc(v_val_4805_);
lean_dec_ref_known(v___x_4802_, 1);
v___y_4797_ = v_val_4805_;
goto v___jp_4796_;
}
v___jp_4796_:
{
lean_object* v___x_4798_; lean_object* v___x_4800_; 
v___x_4798_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_4784_, v_inst_4785_, v_snd_4791_, v_e_4789_, v___y_4797_);
if (v_isShared_4794_ == 0)
{
lean_ctor_set(v___x_4793_, 1, v___x_4798_);
lean_ctor_set(v___x_4793_, 0, v___x_4795_);
v___x_4800_ = v___x_4793_;
goto v_reusejp_4799_;
}
else
{
lean_object* v_reuseFailAlloc_4801_; 
v_reuseFailAlloc_4801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4801_, 0, v___x_4795_);
lean_ctor_set(v_reuseFailAlloc_4801_, 1, v___x_4798_);
v___x_4800_ = v_reuseFailAlloc_4801_;
goto v_reusejp_4799_;
}
v_reusejp_4799_:
{
return v___x_4800_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___boxed(lean_object* v_inst_4807_, lean_object* v_inst_4808_, lean_object* v_snd_4809_, lean_object* v_inst_4810_, lean_object* v_s_4811_, lean_object* v_e_4812_){
_start:
{
lean_object* v_res_4813_; 
v_res_4813_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0(v_inst_4807_, v_inst_4808_, v_snd_4809_, v_inst_4810_, v_s_4811_, v_e_4812_);
lean_dec(v_inst_4810_);
lean_dec(v_snd_4809_);
return v_res_4813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1(lean_object* v_inst_4814_, lean_object* v_inst_4815_, lean_object* v_inst_4816_, lean_object* v_oldState_4817_, lean_object* v_newState_4818_, lean_object* v_x_4819_, lean_object* v_s_4820_){
_start:
{
lean_object* v_fst_4821_; lean_object* v_snd_4822_; lean_object* v_fst_4823_; lean_object* v___f_4824_; lean_object* v_newEntries_4825_; lean_object* v___x_4826_; 
v_fst_4821_ = lean_ctor_get(v_newState_4818_, 0);
lean_inc(v_fst_4821_);
v_snd_4822_ = lean_ctor_get(v_newState_4818_, 1);
lean_inc(v_snd_4822_);
lean_dec_ref(v_newState_4818_);
v_fst_4823_ = lean_ctor_get(v_oldState_4817_, 0);
v___f_4824_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_4824_, 0, v_inst_4814_);
lean_closure_set(v___f_4824_, 1, v_inst_4815_);
lean_closure_set(v___f_4824_, 2, v_snd_4822_);
lean_closure_set(v___f_4824_, 3, v_inst_4816_);
v_newEntries_4825_ = l_Lean_takeNewEntries___redArg(v_fst_4821_, v_fst_4823_);
v___x_4826_ = l_List_foldl___redArg(v___f_4824_, v_s_4820_, v_newEntries_4825_);
return v___x_4826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1___boxed(lean_object* v_inst_4827_, lean_object* v_inst_4828_, lean_object* v_inst_4829_, lean_object* v_oldState_4830_, lean_object* v_newState_4831_, lean_object* v_x_4832_, lean_object* v_s_4833_){
_start:
{
lean_object* v_res_4834_; 
v_res_4834_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1(v_inst_4827_, v_inst_4828_, v_inst_4829_, v_oldState_4830_, v_newState_4831_, v_x_4832_, v_s_4833_);
lean_dec(v_x_4832_);
lean_dec_ref(v_oldState_4830_);
return v_res_4834_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0(void){
_start:
{
lean_object* v___x_4835_; lean_object* v___x_4836_; 
v___x_4835_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0);
v___x_4836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4836_, 0, v___x_4835_);
return v___x_4836_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1(void){
_start:
{
lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; 
v___x_4837_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0);
v___x_4838_ = lean_box(0);
v___x_4839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4839_, 0, v___x_4838_);
lean_ctor_set(v___x_4839_, 1, v___x_4837_);
return v___x_4839_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2(void){
_start:
{
lean_object* v___x_4840_; lean_object* v___x_4841_; 
v___x_4840_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1);
v___x_4841_ = lean_alloc_closure((void*)(l_instMonadEIO___aux__5___boxed), 4, 3);
lean_closure_set(v___x_4841_, 0, lean_box(0));
lean_closure_set(v___x_4841_, 1, lean_box(0));
lean_closure_set(v___x_4841_, 2, v___x_4840_);
return v___x_4841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg(lean_object* v_inst_4853_, lean_object* v_inst_4854_, lean_object* v_inst_4855_){
_start:
{
lean_object* v___f_4857_; lean_object* v___x_4858_; lean_object* v___x_4859_; lean_object* v___x_4860_; lean_object* v___x_4861_; uint8_t v___x_4862_; lean_object* v___x_4863_; 
v___f_4857_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1___boxed), 7, 3);
lean_closure_set(v___f_4857_, 0, v_inst_4853_);
lean_closure_set(v___f_4857_, 1, v_inst_4854_);
lean_closure_set(v___f_4857_, 2, v_inst_4855_);
v___x_4858_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2);
v___x_4859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4859_, 0, v___f_4857_);
v___x_4860_ = lean_box(0);
v___x_4861_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8));
v___x_4862_ = 0;
v___x_4863_ = l_Lean_registerEnvExtension___redArg(v___x_4858_, v___x_4859_, v___x_4860_, v___x_4861_, v___x_4862_, v___x_4862_);
if (lean_obj_tag(v___x_4863_) == 0)
{
lean_object* v_a_4864_; lean_object* v___x_4866_; uint8_t v_isShared_4867_; uint8_t v_isSharedCheck_4871_; 
v_a_4864_ = lean_ctor_get(v___x_4863_, 0);
v_isSharedCheck_4871_ = !lean_is_exclusive(v___x_4863_);
if (v_isSharedCheck_4871_ == 0)
{
v___x_4866_ = v___x_4863_;
v_isShared_4867_ = v_isSharedCheck_4871_;
goto v_resetjp_4865_;
}
else
{
lean_inc(v_a_4864_);
lean_dec(v___x_4863_);
v___x_4866_ = lean_box(0);
v_isShared_4867_ = v_isSharedCheck_4871_;
goto v_resetjp_4865_;
}
v_resetjp_4865_:
{
lean_object* v___x_4869_; 
if (v_isShared_4867_ == 0)
{
v___x_4869_ = v___x_4866_;
goto v_reusejp_4868_;
}
else
{
lean_object* v_reuseFailAlloc_4870_; 
v_reuseFailAlloc_4870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4870_, 0, v_a_4864_);
v___x_4869_ = v_reuseFailAlloc_4870_;
goto v_reusejp_4868_;
}
v_reusejp_4868_:
{
return v___x_4869_;
}
}
}
else
{
lean_object* v_a_4872_; lean_object* v___x_4874_; uint8_t v_isShared_4875_; uint8_t v_isSharedCheck_4879_; 
v_a_4872_ = lean_ctor_get(v___x_4863_, 0);
v_isSharedCheck_4879_ = !lean_is_exclusive(v___x_4863_);
if (v_isSharedCheck_4879_ == 0)
{
v___x_4874_ = v___x_4863_;
v_isShared_4875_ = v_isSharedCheck_4879_;
goto v_resetjp_4873_;
}
else
{
lean_inc(v_a_4872_);
lean_dec(v___x_4863_);
v___x_4874_ = lean_box(0);
v_isShared_4875_ = v_isSharedCheck_4879_;
goto v_resetjp_4873_;
}
v_resetjp_4873_:
{
lean_object* v___x_4877_; 
if (v_isShared_4875_ == 0)
{
v___x_4877_ = v___x_4874_;
goto v_reusejp_4876_;
}
else
{
lean_object* v_reuseFailAlloc_4878_; 
v_reuseFailAlloc_4878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4878_, 0, v_a_4872_);
v___x_4877_ = v_reuseFailAlloc_4878_;
goto v_reusejp_4876_;
}
v_reusejp_4876_:
{
return v___x_4877_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___boxed(lean_object* v_inst_4880_, lean_object* v_inst_4881_, lean_object* v_inst_4882_, lean_object* v_a_4883_){
_start:
{
lean_object* v_res_4884_; 
v_res_4884_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg(v_inst_4880_, v_inst_4881_, v_inst_4882_);
return v_res_4884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register(lean_object* v_00_u03b1_4885_, lean_object* v_00_u03b2_4886_, lean_object* v_inst_4887_, lean_object* v_inst_4888_, lean_object* v_inst_4889_){
_start:
{
lean_object* v___x_4891_; 
v___x_4891_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg(v_inst_4887_, v_inst_4888_, v_inst_4889_);
return v___x_4891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___boxed(lean_object* v_00_u03b1_4892_, lean_object* v_00_u03b2_4893_, lean_object* v_inst_4894_, lean_object* v_inst_4895_, lean_object* v_inst_4896_, lean_object* v_a_4897_){
_start:
{
lean_object* v_res_4898_; 
v_res_4898_ = l_Lean_Compiler_LCNF_CacheExtension_register(v_00_u03b1_4892_, v_00_u03b2_4893_, v_inst_4894_, v_inst_4895_, v_inst_4896_);
return v_res_4898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___lam__0(lean_object* v_a_4899_, lean_object* v_inst_4900_, lean_object* v_inst_4901_, lean_object* v_b_4902_, lean_object* v_x_4903_){
_start:
{
lean_object* v_fst_4904_; lean_object* v_snd_4905_; lean_object* v___x_4907_; uint8_t v_isShared_4908_; uint8_t v_isSharedCheck_4914_; 
v_fst_4904_ = lean_ctor_get(v_x_4903_, 0);
v_snd_4905_ = lean_ctor_get(v_x_4903_, 1);
v_isSharedCheck_4914_ = !lean_is_exclusive(v_x_4903_);
if (v_isSharedCheck_4914_ == 0)
{
v___x_4907_ = v_x_4903_;
v_isShared_4908_ = v_isSharedCheck_4914_;
goto v_resetjp_4906_;
}
else
{
lean_inc(v_snd_4905_);
lean_inc(v_fst_4904_);
lean_dec(v_x_4903_);
v___x_4907_ = lean_box(0);
v_isShared_4908_ = v_isSharedCheck_4914_;
goto v_resetjp_4906_;
}
v_resetjp_4906_:
{
lean_object* v___x_4909_; lean_object* v___x_4910_; lean_object* v___x_4912_; 
lean_inc(v_a_4899_);
v___x_4909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4909_, 0, v_a_4899_);
lean_ctor_set(v___x_4909_, 1, v_fst_4904_);
v___x_4910_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_4900_, v_inst_4901_, v_snd_4905_, v_a_4899_, v_b_4902_);
if (v_isShared_4908_ == 0)
{
lean_ctor_set(v___x_4907_, 1, v___x_4910_);
lean_ctor_set(v___x_4907_, 0, v___x_4909_);
v___x_4912_ = v___x_4907_;
goto v_reusejp_4911_;
}
else
{
lean_object* v_reuseFailAlloc_4913_; 
v_reuseFailAlloc_4913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4913_, 0, v___x_4909_);
lean_ctor_set(v_reuseFailAlloc_4913_, 1, v___x_4910_);
v___x_4912_ = v_reuseFailAlloc_4913_;
goto v_reusejp_4911_;
}
v_reusejp_4911_:
{
return v___x_4912_;
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0(void){
_start:
{
lean_object* v___x_4915_; lean_object* v___x_4916_; 
v___x_4915_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0);
v___x_4916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4916_, 0, v___x_4915_);
return v___x_4916_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1(void){
_start:
{
lean_object* v___x_4917_; lean_object* v___x_4918_; 
v___x_4917_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0, &l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0);
v___x_4918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4918_, 0, v___x_4917_);
lean_ctor_set(v___x_4918_, 1, v___x_4917_);
return v___x_4918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(lean_object* v_inst_4919_, lean_object* v_inst_4920_, lean_object* v_ext_4921_, lean_object* v_a_4922_, lean_object* v_b_4923_, lean_object* v_a_4924_){
_start:
{
lean_object* v___f_4926_; lean_object* v___x_4927_; lean_object* v_env_4928_; lean_object* v_nextMacroScope_4929_; lean_object* v_ngen_4930_; lean_object* v_auxDeclNGen_4931_; lean_object* v_traceState_4932_; lean_object* v_recordedDeps_4933_; lean_object* v_messages_4934_; lean_object* v_infoState_4935_; lean_object* v_snapshotTasks_4936_; lean_object* v___x_4938_; uint8_t v_isShared_4939_; uint8_t v_isSharedCheck_4956_; 
v___f_4926_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___lam__0), 5, 4);
lean_closure_set(v___f_4926_, 0, v_a_4922_);
lean_closure_set(v___f_4926_, 1, v_inst_4919_);
lean_closure_set(v___f_4926_, 2, v_inst_4920_);
lean_closure_set(v___f_4926_, 3, v_b_4923_);
v___x_4927_ = lean_st_ref_take(v_a_4924_);
v_env_4928_ = lean_ctor_get(v___x_4927_, 0);
v_nextMacroScope_4929_ = lean_ctor_get(v___x_4927_, 1);
v_ngen_4930_ = lean_ctor_get(v___x_4927_, 2);
v_auxDeclNGen_4931_ = lean_ctor_get(v___x_4927_, 3);
v_traceState_4932_ = lean_ctor_get(v___x_4927_, 4);
v_recordedDeps_4933_ = lean_ctor_get(v___x_4927_, 6);
v_messages_4934_ = lean_ctor_get(v___x_4927_, 7);
v_infoState_4935_ = lean_ctor_get(v___x_4927_, 8);
v_snapshotTasks_4936_ = lean_ctor_get(v___x_4927_, 9);
v_isSharedCheck_4956_ = !lean_is_exclusive(v___x_4927_);
if (v_isSharedCheck_4956_ == 0)
{
lean_object* v_unused_4957_; 
v_unused_4957_ = lean_ctor_get(v___x_4927_, 5);
lean_dec(v_unused_4957_);
v___x_4938_ = v___x_4927_;
v_isShared_4939_ = v_isSharedCheck_4956_;
goto v_resetjp_4937_;
}
else
{
lean_inc(v_snapshotTasks_4936_);
lean_inc(v_infoState_4935_);
lean_inc(v_messages_4934_);
lean_inc(v_recordedDeps_4933_);
lean_inc(v_traceState_4932_);
lean_inc(v_auxDeclNGen_4931_);
lean_inc(v_ngen_4930_);
lean_inc(v_nextMacroScope_4929_);
lean_inc(v_env_4928_);
lean_dec(v___x_4927_);
v___x_4938_ = lean_box(0);
v_isShared_4939_ = v_isSharedCheck_4956_;
goto v_resetjp_4937_;
}
v_resetjp_4937_:
{
lean_object* v_asyncMode_4940_; uint8_t v_logWrites_4941_; lean_object* v___x_4942_; lean_object* v___y_4944_; lean_object* v___x_4951_; uint8_t v___x_4952_; 
v_asyncMode_4940_ = lean_ctor_get(v_ext_4921_, 2);
lean_inc(v_asyncMode_4940_);
v_logWrites_4941_ = lean_ctor_get_uint8(v_ext_4921_, sizeof(void*)*6);
v___x_4942_ = lean_box(0);
v___x_4951_ = lean_box(0);
v___x_4952_ = 1;
if (v_logWrites_4941_ == 0)
{
lean_object* v___x_4953_; 
v___x_4953_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_ext_4921_, v_env_4928_, v___f_4926_, v_asyncMode_4940_, v___x_4951_, v___x_4952_);
lean_dec(v_asyncMode_4940_);
v___y_4944_ = v___x_4953_;
goto v___jp_4943_;
}
else
{
lean_object* v___x_4954_; lean_object* v___x_4955_; 
lean_inc_ref(v_ext_4921_);
v___x_4954_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_ext_4921_, v_env_4928_);
lean_dec_ref(v_env_4928_);
v___x_4955_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_ext_4921_, v___x_4954_, v___f_4926_, v_asyncMode_4940_, v___x_4951_, v___x_4952_);
lean_dec(v_asyncMode_4940_);
v___y_4944_ = v___x_4955_;
goto v___jp_4943_;
}
v___jp_4943_:
{
lean_object* v___x_4945_; lean_object* v___x_4947_; 
v___x_4945_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1, &l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1);
if (v_isShared_4939_ == 0)
{
lean_ctor_set(v___x_4938_, 5, v___x_4945_);
lean_ctor_set(v___x_4938_, 0, v___y_4944_);
v___x_4947_ = v___x_4938_;
goto v_reusejp_4946_;
}
else
{
lean_object* v_reuseFailAlloc_4950_; 
v_reuseFailAlloc_4950_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4950_, 0, v___y_4944_);
lean_ctor_set(v_reuseFailAlloc_4950_, 1, v_nextMacroScope_4929_);
lean_ctor_set(v_reuseFailAlloc_4950_, 2, v_ngen_4930_);
lean_ctor_set(v_reuseFailAlloc_4950_, 3, v_auxDeclNGen_4931_);
lean_ctor_set(v_reuseFailAlloc_4950_, 4, v_traceState_4932_);
lean_ctor_set(v_reuseFailAlloc_4950_, 5, v___x_4945_);
lean_ctor_set(v_reuseFailAlloc_4950_, 6, v_recordedDeps_4933_);
lean_ctor_set(v_reuseFailAlloc_4950_, 7, v_messages_4934_);
lean_ctor_set(v_reuseFailAlloc_4950_, 8, v_infoState_4935_);
lean_ctor_set(v_reuseFailAlloc_4950_, 9, v_snapshotTasks_4936_);
v___x_4947_ = v_reuseFailAlloc_4950_;
goto v_reusejp_4946_;
}
v_reusejp_4946_:
{
lean_object* v___x_4948_; lean_object* v___x_4949_; 
v___x_4948_ = lean_st_ref_put(v_a_4924_, v___x_4947_);
v___x_4949_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4949_, 0, v___x_4942_);
return v___x_4949_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___boxed(lean_object* v_inst_4958_, lean_object* v_inst_4959_, lean_object* v_ext_4960_, lean_object* v_a_4961_, lean_object* v_b_4962_, lean_object* v_a_4963_, lean_object* v_a_4964_){
_start:
{
lean_object* v_res_4965_; 
v_res_4965_ = l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(v_inst_4958_, v_inst_4959_, v_ext_4960_, v_a_4961_, v_b_4962_, v_a_4963_);
lean_dec(v_a_4963_);
return v_res_4965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert(lean_object* v_00_u03b1_4966_, lean_object* v_00_u03b2_4967_, lean_object* v_inst_4968_, lean_object* v_inst_4969_, lean_object* v_inst_4970_, lean_object* v_ext_4971_, lean_object* v_a_4972_, lean_object* v_b_4973_, lean_object* v_a_4974_, lean_object* v_a_4975_){
_start:
{
lean_object* v___x_4977_; 
v___x_4977_ = l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(v_inst_4968_, v_inst_4969_, v_ext_4971_, v_a_4972_, v_b_4973_, v_a_4975_);
return v___x_4977_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___boxed(lean_object* v_00_u03b1_4978_, lean_object* v_00_u03b2_4979_, lean_object* v_inst_4980_, lean_object* v_inst_4981_, lean_object* v_inst_4982_, lean_object* v_ext_4983_, lean_object* v_a_4984_, lean_object* v_b_4985_, lean_object* v_a_4986_, lean_object* v_a_4987_, lean_object* v_a_4988_){
_start:
{
lean_object* v_res_4989_; 
v_res_4989_ = l_Lean_Compiler_LCNF_CacheExtension_insert(v_00_u03b1_4978_, v_00_u03b2_4979_, v_inst_4980_, v_inst_4981_, v_inst_4982_, v_ext_4983_, v_a_4984_, v_b_4985_, v_a_4986_, v_a_4987_);
lean_dec(v_a_4987_);
lean_dec_ref(v_a_4986_);
lean_dec(v_inst_4982_);
return v_res_4989_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_4990_; 
v___x_4990_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_4990_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1(void){
_start:
{
lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; 
v___x_4991_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0, &l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0);
v___x_4992_ = lean_box(0);
v___x_4993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4993_, 0, v___x_4992_);
lean_ctor_set(v___x_4993_, 1, v___x_4991_);
return v___x_4993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(lean_object* v_inst_4994_, lean_object* v_inst_4995_, lean_object* v_ext_4996_, lean_object* v_a_4997_, lean_object* v_a_4998_){
_start:
{
lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v_env_5002_; lean_object* v_asyncMode_5003_; lean_object* v___x_5004_; uint8_t v___x_5005_; lean_object* v___x_5006_; lean_object* v_snd_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; 
v___x_5000_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1, &l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1);
v___x_5001_ = lean_st_ref_get(v_a_4998_);
v_env_5002_ = lean_ctor_get(v___x_5001_, 0);
lean_inc_ref(v_env_5002_);
lean_dec(v___x_5001_);
v_asyncMode_5003_ = lean_ctor_get(v_ext_4996_, 2);
v___x_5004_ = lean_box(0);
v___x_5005_ = 0;
v___x_5006_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_5000_, v_ext_4996_, v_env_5002_, v_asyncMode_5003_, v___x_5004_, v___x_5005_);
v_snd_5007_ = lean_ctor_get(v___x_5006_, 1);
lean_inc(v_snd_5007_);
lean_dec(v___x_5006_);
v___x_5008_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_4994_, v_inst_4995_, v_snd_5007_, v_a_4997_);
lean_dec(v_snd_5007_);
v___x_5009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5009_, 0, v___x_5008_);
return v___x_5009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___boxed(lean_object* v_inst_5010_, lean_object* v_inst_5011_, lean_object* v_ext_5012_, lean_object* v_a_5013_, lean_object* v_a_5014_, lean_object* v_a_5015_){
_start:
{
lean_object* v_res_5016_; 
v_res_5016_ = l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(v_inst_5010_, v_inst_5011_, v_ext_5012_, v_a_5013_, v_a_5014_);
lean_dec(v_a_5014_);
lean_dec_ref(v_ext_5012_);
return v_res_5016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f(lean_object* v_00_u03b1_5017_, lean_object* v_00_u03b2_5018_, lean_object* v_inst_5019_, lean_object* v_inst_5020_, lean_object* v_inst_5021_, lean_object* v_ext_5022_, lean_object* v_a_5023_, lean_object* v_a_5024_, lean_object* v_a_5025_){
_start:
{
lean_object* v___x_5027_; 
v___x_5027_ = l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(v_inst_5019_, v_inst_5020_, v_ext_5022_, v_a_5023_, v_a_5025_);
return v___x_5027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___boxed(lean_object* v_00_u03b1_5028_, lean_object* v_00_u03b2_5029_, lean_object* v_inst_5030_, lean_object* v_inst_5031_, lean_object* v_inst_5032_, lean_object* v_ext_5033_, lean_object* v_a_5034_, lean_object* v_a_5035_, lean_object* v_a_5036_, lean_object* v_a_5037_){
_start:
{
lean_object* v_res_5038_; 
v_res_5038_ = l_Lean_Compiler_LCNF_CacheExtension_find_x3f(v_00_u03b1_5028_, v_00_u03b2_5029_, v_inst_5030_, v_inst_5031_, v_inst_5032_, v_ext_5033_, v_a_5034_, v_a_5035_, v_a_5036_);
lean_dec(v_a_5036_);
lean_dec_ref(v_a_5035_);
lean_dec_ref(v_ext_5033_);
lean_dec(v_inst_5032_);
return v_res_5038_;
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
