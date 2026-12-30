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
lean_object* v___x_302_; lean_object* v_a_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_318_; 
v___x_302_ = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_300_);
v_a_303_ = lean_ctor_get(v___x_302_, 0);
v_isSharedCheck_318_ = !lean_is_exclusive(v___x_302_);
if (v_isSharedCheck_318_ == 0)
{
v___x_305_ = v___x_302_;
v_isShared_306_ = v_isSharedCheck_318_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_a_303_);
lean_dec(v___x_302_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_318_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
uint8_t v___x_307_; 
v___x_307_ = lean_unbox(v_a_303_);
lean_dec(v_a_303_);
if (v___x_307_ == 0)
{
uint8_t v___x_308_; lean_object* v___x_309_; lean_object* v___x_311_; 
v___x_308_ = 1;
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
else
{
uint8_t v___x_313_; lean_object* v___x_314_; lean_object* v___x_316_; 
v___x_313_ = 0;
v___x_314_ = lean_box(v___x_313_);
if (v_isShared_306_ == 0)
{
lean_ctor_set(v___x_305_, 0, v___x_314_);
v___x_316_ = v___x_305_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v___x_314_);
v___x_316_ = v_reuseFailAlloc_317_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
return v___x_316_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___redArg___boxed(lean_object* v_a_319_, lean_object* v_a_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Lean_Compiler_LCNF_inBasePhase___redArg(v_a_319_);
lean_dec_ref(v_a_319_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase(lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = l_Lean_Compiler_LCNF_inBasePhase___redArg(v_a_322_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inBasePhase___boxed(lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_){
_start:
{
lean_object* v_res_333_; 
v_res_333_ = l_Lean_Compiler_LCNF_inBasePhase(v_a_328_, v_a_329_, v_a_330_, v_a_331_);
lean_dec(v_a_331_);
lean_dec_ref(v_a_330_);
lean_dec(v_a_329_);
lean_dec_ref(v_a_328_);
return v_res_333_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0(void){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_334_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1(void){
_start:
{
lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_335_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0);
v___x_336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
return v___x_336_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2(void){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_337_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__1);
v___x_338_ = lean_unsigned_to_nat(0u);
v___x_339_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_339_, 0, v___x_338_);
lean_ctor_set(v___x_339_, 1, v___x_338_);
lean_ctor_set(v___x_339_, 2, v___x_338_);
lean_ctor_set(v___x_339_, 3, v___x_338_);
lean_ctor_set(v___x_339_, 4, v___x_337_);
lean_ctor_set(v___x_339_, 5, v___x_337_);
lean_ctor_set(v___x_339_, 6, v___x_337_);
lean_ctor_set(v___x_339_, 7, v___x_337_);
lean_ctor_set(v___x_339_, 8, v___x_337_);
lean_ctor_set(v___x_339_, 9, v___x_337_);
lean_ctor_set(v___x_339_, 10, v___x_337_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0(lean_object* v_msgData_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_){
_start:
{
lean_object* v___x_346_; lean_object* v_env_347_; lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_346_ = lean_st_ref_get(v___y_344_);
v_env_347_ = lean_ctor_get(v___x_346_, 0);
lean_inc_ref(v_env_347_);
lean_dec(v___x_346_);
v___x_348_ = lean_st_ref_get(v___y_342_);
v___x_349_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_341_);
if (lean_ptr_tag(v___x_349_) == 0)
{
lean_object* v_a_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_371_; 
v_a_350_ = lean_ctor_get(v___x_349_, 0);
v_isSharedCheck_371_ = !lean_is_exclusive(v___x_349_);
if (v_isSharedCheck_371_ == 0)
{
v___x_352_ = v___x_349_;
v_isShared_353_ = v_isSharedCheck_371_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_a_350_);
lean_dec(v___x_349_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_371_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v_lctx_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_369_; 
v_lctx_354_ = lean_ctor_get(v___x_348_, 0);
v_isSharedCheck_369_ = !lean_is_exclusive(v___x_348_);
if (v_isSharedCheck_369_ == 0)
{
lean_object* v_unused_370_; 
v_unused_370_ = lean_ctor_get(v___x_348_, 1);
lean_dec(v_unused_370_);
v___x_356_ = v___x_348_;
v_isShared_357_ = v_isSharedCheck_369_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_lctx_354_);
lean_dec(v___x_348_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_369_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
uint8_t v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_358_ = lean_unbox(v_a_350_);
lean_dec(v_a_350_);
v___x_359_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_354_, v___x_358_);
lean_dec_ref(v_lctx_354_);
v___x_360_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_343_);
v___x_361_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2);
v___x_362_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_362_, 0, v_env_347_);
lean_ctor_set(v___x_362_, 1, v___x_361_);
lean_ctor_set(v___x_362_, 2, v___x_359_);
lean_ctor_set(v___x_362_, 3, v___x_360_);
if (v_isShared_357_ == 0)
{
lean_ctor_set_tag(v___x_356_, 4);
lean_ctor_set(v___x_356_, 1, v_msgData_340_);
lean_ctor_set(v___x_356_, 0, v___x_362_);
v___x_364_ = v___x_356_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_362_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v_msgData_340_);
v___x_364_ = v_reuseFailAlloc_368_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_366_; 
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 0, v___x_364_);
v___x_366_ = v___x_352_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_364_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
}
}
}
else
{
lean_object* v_a_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_379_; 
lean_dec(v___x_348_);
lean_dec_ref(v_env_347_);
lean_dec_ref(v_msgData_340_);
v_a_372_ = lean_ctor_get(v___x_349_, 0);
v_isSharedCheck_379_ = !lean_is_exclusive(v___x_349_);
if (v_isSharedCheck_379_ == 0)
{
v___x_374_ = v___x_349_;
v_isShared_375_ = v_isSharedCheck_379_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_a_372_);
lean_dec(v___x_349_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_379_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v___x_377_; 
if (v_isShared_375_ == 0)
{
v___x_377_ = v___x_374_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_a_372_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed(lean_object* v_msgData_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0(v_msgData_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_);
lean_dec(v___y_384_);
lean_dec_ref(v___y_383_);
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(lean_object* v_msg_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
lean_object* v_ref_395_; lean_object* v___x_396_; lean_object* v_env_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
v_ref_395_ = lean_ctor_get(v___y_392_, 2);
v___x_396_ = lean_st_ref_get(v___y_393_);
v_env_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc_ref(v_env_397_);
lean_dec(v___x_396_);
v___x_398_ = lean_st_ref_get(v___y_391_);
v___x_399_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_390_);
if (lean_ptr_tag(v___x_399_) == 0)
{
lean_object* v_a_400_; lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_422_; 
v_a_400_ = lean_ctor_get(v___x_399_, 0);
v_isSharedCheck_422_ = !lean_is_exclusive(v___x_399_);
if (v_isSharedCheck_422_ == 0)
{
v___x_402_ = v___x_399_;
v_isShared_403_ = v_isSharedCheck_422_;
goto v_resetjp_401_;
}
else
{
lean_inc(v_a_400_);
lean_dec(v___x_399_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_422_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
lean_object* v_lctx_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_420_; 
v_lctx_404_ = lean_ctor_get(v___x_398_, 0);
v_isSharedCheck_420_ = !lean_is_exclusive(v___x_398_);
if (v_isSharedCheck_420_ == 0)
{
lean_object* v_unused_421_; 
v_unused_421_ = lean_ctor_get(v___x_398_, 1);
lean_dec(v_unused_421_);
v___x_406_ = v___x_398_;
v_isShared_407_ = v_isSharedCheck_420_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_lctx_404_);
lean_dec(v___x_398_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_420_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
uint8_t v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_414_; 
v___x_408_ = lean_unbox(v_a_400_);
lean_dec(v_a_400_);
v___x_409_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_404_, v___x_408_);
lean_dec_ref(v_lctx_404_);
v___x_410_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_392_);
v___x_411_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__2);
v___x_412_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_412_, 0, v_env_397_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
lean_ctor_set(v___x_412_, 2, v___x_409_);
lean_ctor_set(v___x_412_, 3, v___x_410_);
if (v_isShared_407_ == 0)
{
lean_ctor_set_tag(v___x_406_, 4);
lean_ctor_set(v___x_406_, 1, v_msg_389_);
lean_ctor_set(v___x_406_, 0, v___x_412_);
v___x_414_ = v___x_406_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v___x_412_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_msg_389_);
v___x_414_ = v_reuseFailAlloc_419_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
lean_object* v___x_415_; lean_object* v___x_417_; 
lean_inc(v_ref_395_);
v___x_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_415_, 0, v_ref_395_);
lean_ctor_set(v___x_415_, 1, v___x_414_);
if (v_isShared_403_ == 0)
{
lean_ctor_set_tag(v___x_402_, 1);
lean_ctor_set(v___x_402_, 0, v___x_415_);
v___x_417_ = v___x_402_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_415_);
v___x_417_ = v_reuseFailAlloc_418_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
return v___x_417_;
}
}
}
}
}
else
{
lean_object* v_a_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_430_; 
lean_dec(v___x_398_);
lean_dec_ref(v_env_397_);
lean_dec_ref(v_msg_389_);
v_a_423_ = lean_ctor_get(v___x_399_, 0);
v_isSharedCheck_430_ = !lean_is_exclusive(v___x_399_);
if (v_isSharedCheck_430_ == 0)
{
v___x_425_ = v___x_399_;
v_isShared_426_ = v_isSharedCheck_430_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_a_423_);
lean_dec(v___x_399_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_430_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_428_; 
if (v_isShared_426_ == 0)
{
v___x_428_ = v___x_425_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v_a_423_);
v___x_428_ = v_reuseFailAlloc_429_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
return v___x_428_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg___boxed(lean_object* v_msg_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v_msg_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
lean_dec(v___y_435_);
lean_dec_ref(v___y_434_);
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1(lean_object* v_00_u03b1_438_, lean_object* v_msg_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v_msg_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___boxed(lean_object* v_00_u03b1_446_, lean_object* v_msg_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_){
_start:
{
lean_object* v_res_453_; 
v_res_453_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1(v_00_u03b1_446_, v_msg_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_);
lean_dec(v___y_451_);
lean_dec_ref(v___y_450_);
lean_dec(v___y_449_);
lean_dec_ref(v___y_448_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(lean_object* v_a_454_, lean_object* v_x_455_){
_start:
{
if (!lean_is_scalar(v_x_455_))
{
lean_object* v_key_457_; lean_object* v_value_458_; lean_object* v_tail_459_; uint8_t v___x_460_; 
v_key_457_ = lean_ctor_get(v_x_455_, 0);
v_value_458_ = lean_ctor_get(v_x_455_, 1);
v_tail_459_ = lean_ctor_get(v_x_455_, 2);
v___x_460_ = l_Lean_instBEqFVarId_beq(v_key_457_, v_a_454_);
if (v___x_460_ == 0)
{
v_x_455_ = v_tail_459_;
goto _start;
}
else
{
lean_object* v___x_462_; 
lean_inc(v_value_458_);
v___x_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_462_, 0, v_value_458_);
return v___x_462_;
}
}
else
{
lean_object* v___x_456_; 
v___x_456_ = lean_box(0);
return v___x_456_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg___boxed(lean_object* v_a_463_, lean_object* v_x_464_){
_start:
{
lean_object* v_res_465_; 
v_res_465_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(v_a_463_, v_x_464_);
lean_dec(v_x_464_);
lean_dec(v_a_463_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(lean_object* v_m_466_, lean_object* v_a_467_){
_start:
{
lean_object* v_buckets_468_; lean_object* v___x_469_; uint64_t v___x_470_; uint64_t v___x_471_; uint64_t v___x_472_; uint64_t v_fold_473_; uint64_t v___x_474_; uint64_t v___x_475_; uint64_t v___x_476_; size_t v___x_477_; size_t v___x_478_; size_t v___x_479_; size_t v___x_480_; size_t v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; 
v_buckets_468_ = lean_ctor_get(v_m_466_, 1);
v___x_469_ = lean_array_get_size(v_buckets_468_);
v___x_470_ = l_Lean_instHashableFVarId_hash(v_a_467_);
v___x_471_ = 32ULL;
v___x_472_ = lean_uint64_shift_right(v___x_470_, v___x_471_);
v_fold_473_ = lean_uint64_xor(v___x_470_, v___x_472_);
v___x_474_ = 16ULL;
v___x_475_ = lean_uint64_shift_right(v_fold_473_, v___x_474_);
v___x_476_ = lean_uint64_xor(v_fold_473_, v___x_475_);
v___x_477_ = lean_uint64_to_usize(v___x_476_);
v___x_478_ = lean_usize_of_nat(v___x_469_);
v___x_479_ = ((size_t)1ULL);
v___x_480_ = lean_usize_sub(v___x_478_, v___x_479_);
v___x_481_ = lean_usize_land(v___x_477_, v___x_480_);
v___x_482_ = lean_array_uget_borrowed(v_buckets_468_, v___x_481_);
v___x_483_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(v_a_467_, v___x_482_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg___boxed(lean_object* v_m_484_, lean_object* v_a_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_m_484_, v_a_485_);
lean_dec(v_a_485_);
lean_dec_ref(v_m_484_);
return v_res_486_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getType___closed__1(void){
_start:
{
lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_488_ = ((lean_object*)(l_Lean_Compiler_LCNF_getType___closed__0));
v___x_489_ = l_Lean_stringToMessageData(v___x_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getType(lean_object* v_fvarId_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_){
_start:
{
lean_object* v___x_496_; lean_object* v_lctx_497_; lean_object* v___x_499_; uint8_t v_isShared_500_; uint8_t v_isSharedCheck_562_; 
v___x_496_ = lean_st_ref_get(v_a_492_);
v_lctx_497_ = lean_ctor_get(v___x_496_, 0);
v_isSharedCheck_562_ = !lean_is_exclusive(v___x_496_);
if (v_isSharedCheck_562_ == 0)
{
lean_object* v_unused_563_; 
v_unused_563_ = lean_ctor_get(v___x_496_, 1);
lean_dec(v_unused_563_);
v___x_499_ = v___x_496_;
v_isShared_500_ = v_isSharedCheck_562_;
goto v_resetjp_498_;
}
else
{
lean_inc(v_lctx_497_);
lean_dec(v___x_496_);
v___x_499_ = lean_box(0);
v_isShared_500_ = v_isSharedCheck_562_;
goto v_resetjp_498_;
}
v_resetjp_498_:
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_491_);
if (lean_ptr_tag(v___x_501_) == 0)
{
lean_object* v_a_502_; lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_553_; 
v_a_502_ = lean_ctor_get(v___x_501_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v___x_501_);
if (v_isSharedCheck_553_ == 0)
{
v___x_504_ = v___x_501_;
v_isShared_505_ = v_isSharedCheck_553_;
goto v_resetjp_503_;
}
else
{
lean_inc(v_a_502_);
lean_dec(v___x_501_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_553_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
lean_object* v___y_507_; lean_object* v___y_521_; lean_object* v___y_536_; uint8_t v___x_550_; 
v___x_550_ = lean_unbox(v_a_502_);
if (v___x_550_ == 0)
{
lean_object* v_letDeclsPure_551_; 
v_letDeclsPure_551_ = lean_ctor_get(v_lctx_497_, 2);
lean_inc_ref(v_letDeclsPure_551_);
v___y_536_ = v_letDeclsPure_551_;
goto v___jp_535_;
}
else
{
lean_object* v_letDeclsImpure_552_; 
v_letDeclsImpure_552_ = lean_ctor_get(v_lctx_497_, 3);
lean_inc_ref(v_letDeclsImpure_552_);
v___y_536_ = v_letDeclsImpure_552_;
goto v___jp_535_;
}
v___jp_506_:
{
lean_object* v___x_508_; 
v___x_508_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_507_, v_fvarId_490_);
lean_dec_ref(v___y_507_);
if (lean_obj_tag(v___x_508_) == 1)
{
lean_object* v_val_509_; lean_object* v_type_510_; lean_object* v___x_512_; 
lean_del_object(v___x_499_);
lean_dec(v_fvarId_490_);
v_val_509_ = lean_ctor_get(v___x_508_, 0);
lean_inc(v_val_509_);
lean_dec_ref_known(v___x_508_, 1);
v_type_510_ = lean_ctor_get(v_val_509_, 3);
lean_inc_ref(v_type_510_);
lean_dec(v_val_509_);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 0, v_type_510_);
v___x_512_ = v___x_504_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_type_510_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
return v___x_512_;
}
}
else
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_517_; 
lean_dec(v___x_508_);
lean_del_object(v___x_504_);
v___x_514_ = lean_obj_once(&l_Lean_Compiler_LCNF_getType___closed__1, &l_Lean_Compiler_LCNF_getType___closed__1_once, _init_l_Lean_Compiler_LCNF_getType___closed__1);
v___x_515_ = l_Lean_MessageData_ofName(v_fvarId_490_);
if (v_isShared_500_ == 0)
{
lean_ctor_set_tag(v___x_499_, 8);
lean_ctor_set(v___x_499_, 1, v___x_515_);
lean_ctor_set(v___x_499_, 0, v___x_514_);
v___x_517_ = v___x_499_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_514_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v___x_515_);
v___x_517_ = v_reuseFailAlloc_519_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_518_; 
v___x_518_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_517_, v_a_491_, v_a_492_, v_a_493_, v_a_494_);
return v___x_518_;
}
}
}
v___jp_520_:
{
lean_object* v___x_522_; 
v___x_522_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_521_, v_fvarId_490_);
lean_dec_ref(v___y_521_);
if (lean_obj_tag(v___x_522_) == 1)
{
lean_object* v_val_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_531_; 
lean_del_object(v___x_504_);
lean_dec(v_a_502_);
lean_del_object(v___x_499_);
lean_dec_ref(v_lctx_497_);
lean_dec(v_fvarId_490_);
v_val_523_ = lean_ctor_get(v___x_522_, 0);
v_isSharedCheck_531_ = !lean_is_exclusive(v___x_522_);
if (v_isSharedCheck_531_ == 0)
{
v___x_525_ = v___x_522_;
v_isShared_526_ = v_isSharedCheck_531_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_val_523_);
lean_dec(v___x_522_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_531_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
lean_object* v_type_527_; lean_object* v___x_529_; 
v_type_527_ = lean_ctor_get(v_val_523_, 2);
lean_inc_ref(v_type_527_);
lean_dec(v_val_523_);
if (v_isShared_526_ == 0)
{
lean_ctor_set_tag(v___x_525_, 0);
lean_ctor_set(v___x_525_, 0, v_type_527_);
v___x_529_ = v___x_525_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_type_527_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
else
{
uint8_t v___x_532_; 
lean_dec(v___x_522_);
v___x_532_ = lean_unbox(v_a_502_);
lean_dec(v_a_502_);
if (v___x_532_ == 0)
{
lean_object* v_funDeclsPure_533_; 
v_funDeclsPure_533_ = lean_ctor_get(v_lctx_497_, 4);
lean_inc_ref(v_funDeclsPure_533_);
lean_dec_ref(v_lctx_497_);
v___y_507_ = v_funDeclsPure_533_;
goto v___jp_506_;
}
else
{
lean_object* v_funDeclsImpure_534_; 
v_funDeclsImpure_534_ = lean_ctor_get(v_lctx_497_, 5);
lean_inc_ref(v_funDeclsImpure_534_);
lean_dec_ref(v_lctx_497_);
v___y_507_ = v_funDeclsImpure_534_;
goto v___jp_506_;
}
}
}
v___jp_535_:
{
lean_object* v___x_537_; 
v___x_537_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_536_, v_fvarId_490_);
lean_dec_ref(v___y_536_);
if (lean_obj_tag(v___x_537_) == 1)
{
lean_object* v_val_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_546_; 
lean_del_object(v___x_504_);
lean_dec(v_a_502_);
lean_del_object(v___x_499_);
lean_dec_ref(v_lctx_497_);
lean_dec(v_fvarId_490_);
v_val_538_ = lean_ctor_get(v___x_537_, 0);
v_isSharedCheck_546_ = !lean_is_exclusive(v___x_537_);
if (v_isSharedCheck_546_ == 0)
{
v___x_540_ = v___x_537_;
v_isShared_541_ = v_isSharedCheck_546_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_val_538_);
lean_dec(v___x_537_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_546_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v_type_542_; lean_object* v___x_544_; 
v_type_542_ = lean_ctor_get(v_val_538_, 2);
lean_inc_ref(v_type_542_);
lean_dec(v_val_538_);
if (v_isShared_541_ == 0)
{
lean_ctor_set_tag(v___x_540_, 0);
lean_ctor_set(v___x_540_, 0, v_type_542_);
v___x_544_ = v___x_540_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v_type_542_);
v___x_544_ = v_reuseFailAlloc_545_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
return v___x_544_;
}
}
}
else
{
uint8_t v___x_547_; 
lean_dec(v___x_537_);
v___x_547_ = lean_unbox(v_a_502_);
if (v___x_547_ == 0)
{
lean_object* v_paramsPure_548_; 
v_paramsPure_548_ = lean_ctor_get(v_lctx_497_, 0);
lean_inc_ref(v_paramsPure_548_);
v___y_521_ = v_paramsPure_548_;
goto v___jp_520_;
}
else
{
lean_object* v_paramsImpure_549_; 
v_paramsImpure_549_ = lean_ctor_get(v_lctx_497_, 1);
lean_inc_ref(v_paramsImpure_549_);
v___y_521_ = v_paramsImpure_549_;
goto v___jp_520_;
}
}
}
}
}
else
{
lean_object* v_a_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_561_; 
lean_del_object(v___x_499_);
lean_dec_ref(v_lctx_497_);
lean_dec(v_fvarId_490_);
v_a_554_ = lean_ctor_get(v___x_501_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_501_);
if (v_isSharedCheck_561_ == 0)
{
v___x_556_ = v___x_501_;
v_isShared_557_ = v_isSharedCheck_561_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_a_554_);
lean_dec(v___x_501_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_561_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___x_559_; 
if (v_isShared_557_ == 0)
{
v___x_559_ = v___x_556_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v_a_554_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getType___boxed(lean_object* v_fvarId_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l_Lean_Compiler_LCNF_getType(v_fvarId_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_);
lean_dec(v_a_568_);
lean_dec_ref(v_a_567_);
lean_dec(v_a_566_);
lean_dec_ref(v_a_565_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0(lean_object* v_00_u03b2_571_, lean_object* v_m_572_, lean_object* v_a_573_){
_start:
{
lean_object* v___x_574_; 
v___x_574_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_m_572_, v_a_573_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___boxed(lean_object* v_00_u03b2_575_, lean_object* v_m_576_, lean_object* v_a_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0(v_00_u03b2_575_, v_m_576_, v_a_577_);
lean_dec(v_a_577_);
lean_dec_ref(v_m_576_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0(lean_object* v_00_u03b2_579_, lean_object* v_a_580_, lean_object* v_x_581_){
_start:
{
lean_object* v___x_582_; 
v___x_582_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___redArg(v_a_580_, v_x_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0___boxed(lean_object* v_00_u03b2_583_, lean_object* v_a_584_, lean_object* v_x_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0_spec__0(v_00_u03b2_583_, v_a_584_, v_x_585_);
lean_dec(v_x_585_);
lean_dec(v_a_584_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getBinderName(lean_object* v_fvarId_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_){
_start:
{
lean_object* v___x_593_; lean_object* v_lctx_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_659_; 
v___x_593_ = lean_st_ref_get(v_a_589_);
v_lctx_594_ = lean_ctor_get(v___x_593_, 0);
v_isSharedCheck_659_ = !lean_is_exclusive(v___x_593_);
if (v_isSharedCheck_659_ == 0)
{
lean_object* v_unused_660_; 
v_unused_660_ = lean_ctor_get(v___x_593_, 1);
lean_dec(v_unused_660_);
v___x_596_ = v___x_593_;
v_isShared_597_ = v_isSharedCheck_659_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_lctx_594_);
lean_dec(v___x_593_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_659_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; 
v___x_598_ = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_588_);
if (lean_ptr_tag(v___x_598_) == 0)
{
lean_object* v_a_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_650_; 
v_a_599_ = lean_ctor_get(v___x_598_, 0);
v_isSharedCheck_650_ = !lean_is_exclusive(v___x_598_);
if (v_isSharedCheck_650_ == 0)
{
v___x_601_ = v___x_598_;
v_isShared_602_ = v_isSharedCheck_650_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_a_599_);
lean_dec(v___x_598_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_650_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___y_604_; lean_object* v___y_618_; lean_object* v___y_633_; uint8_t v___x_647_; 
v___x_647_ = lean_unbox(v_a_599_);
if (v___x_647_ == 0)
{
lean_object* v_letDeclsPure_648_; 
v_letDeclsPure_648_ = lean_ctor_get(v_lctx_594_, 2);
lean_inc_ref(v_letDeclsPure_648_);
v___y_633_ = v_letDeclsPure_648_;
goto v___jp_632_;
}
else
{
lean_object* v_letDeclsImpure_649_; 
v_letDeclsImpure_649_ = lean_ctor_get(v_lctx_594_, 3);
lean_inc_ref(v_letDeclsImpure_649_);
v___y_633_ = v_letDeclsImpure_649_;
goto v___jp_632_;
}
v___jp_603_:
{
lean_object* v___x_605_; 
v___x_605_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_604_, v_fvarId_587_);
lean_dec_ref(v___y_604_);
if (lean_obj_tag(v___x_605_) == 1)
{
lean_object* v_val_606_; lean_object* v_binderName_607_; lean_object* v___x_609_; 
lean_del_object(v___x_596_);
lean_dec(v_fvarId_587_);
v_val_606_ = lean_ctor_get(v___x_605_, 0);
lean_inc(v_val_606_);
lean_dec_ref_known(v___x_605_, 1);
v_binderName_607_ = lean_ctor_get(v_val_606_, 1);
lean_inc(v_binderName_607_);
lean_dec(v_val_606_);
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 0, v_binderName_607_);
v___x_609_ = v___x_601_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_binderName_607_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
else
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_614_; 
lean_dec(v___x_605_);
lean_del_object(v___x_601_);
v___x_611_ = lean_obj_once(&l_Lean_Compiler_LCNF_getType___closed__1, &l_Lean_Compiler_LCNF_getType___closed__1_once, _init_l_Lean_Compiler_LCNF_getType___closed__1);
v___x_612_ = l_Lean_MessageData_ofName(v_fvarId_587_);
if (v_isShared_597_ == 0)
{
lean_ctor_set_tag(v___x_596_, 8);
lean_ctor_set(v___x_596_, 1, v___x_612_);
lean_ctor_set(v___x_596_, 0, v___x_611_);
v___x_614_ = v___x_596_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v___x_612_);
v___x_614_ = v_reuseFailAlloc_616_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
lean_object* v___x_615_; 
v___x_615_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_614_, v_a_588_, v_a_589_, v_a_590_, v_a_591_);
return v___x_615_;
}
}
}
v___jp_617_:
{
lean_object* v___x_619_; 
v___x_619_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_618_, v_fvarId_587_);
lean_dec_ref(v___y_618_);
if (lean_obj_tag(v___x_619_) == 1)
{
lean_object* v_val_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_628_; 
lean_del_object(v___x_601_);
lean_dec(v_a_599_);
lean_del_object(v___x_596_);
lean_dec_ref(v_lctx_594_);
lean_dec(v_fvarId_587_);
v_val_620_ = lean_ctor_get(v___x_619_, 0);
v_isSharedCheck_628_ = !lean_is_exclusive(v___x_619_);
if (v_isSharedCheck_628_ == 0)
{
v___x_622_ = v___x_619_;
v_isShared_623_ = v_isSharedCheck_628_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_val_620_);
lean_dec(v___x_619_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_628_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
lean_object* v_binderName_624_; lean_object* v___x_626_; 
v_binderName_624_ = lean_ctor_get(v_val_620_, 1);
lean_inc(v_binderName_624_);
lean_dec(v_val_620_);
if (v_isShared_623_ == 0)
{
lean_ctor_set_tag(v___x_622_, 0);
lean_ctor_set(v___x_622_, 0, v_binderName_624_);
v___x_626_ = v___x_622_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_binderName_624_);
v___x_626_ = v_reuseFailAlloc_627_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
return v___x_626_;
}
}
}
else
{
uint8_t v___x_629_; 
lean_dec(v___x_619_);
v___x_629_ = lean_unbox(v_a_599_);
lean_dec(v_a_599_);
if (v___x_629_ == 0)
{
lean_object* v_funDeclsPure_630_; 
v_funDeclsPure_630_ = lean_ctor_get(v_lctx_594_, 4);
lean_inc_ref(v_funDeclsPure_630_);
lean_dec_ref(v_lctx_594_);
v___y_604_ = v_funDeclsPure_630_;
goto v___jp_603_;
}
else
{
lean_object* v_funDeclsImpure_631_; 
v_funDeclsImpure_631_ = lean_ctor_get(v_lctx_594_, 5);
lean_inc_ref(v_funDeclsImpure_631_);
lean_dec_ref(v_lctx_594_);
v___y_604_ = v_funDeclsImpure_631_;
goto v___jp_603_;
}
}
}
v___jp_632_:
{
lean_object* v___x_634_; 
v___x_634_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_633_, v_fvarId_587_);
lean_dec_ref(v___y_633_);
if (lean_obj_tag(v___x_634_) == 1)
{
lean_object* v_val_635_; lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_643_; 
lean_del_object(v___x_601_);
lean_dec(v_a_599_);
lean_del_object(v___x_596_);
lean_dec_ref(v_lctx_594_);
lean_dec(v_fvarId_587_);
v_val_635_ = lean_ctor_get(v___x_634_, 0);
v_isSharedCheck_643_ = !lean_is_exclusive(v___x_634_);
if (v_isSharedCheck_643_ == 0)
{
v___x_637_ = v___x_634_;
v_isShared_638_ = v_isSharedCheck_643_;
goto v_resetjp_636_;
}
else
{
lean_inc(v_val_635_);
lean_dec(v___x_634_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_643_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v_binderName_639_; lean_object* v___x_641_; 
v_binderName_639_ = lean_ctor_get(v_val_635_, 1);
lean_inc(v_binderName_639_);
lean_dec(v_val_635_);
if (v_isShared_638_ == 0)
{
lean_ctor_set_tag(v___x_637_, 0);
lean_ctor_set(v___x_637_, 0, v_binderName_639_);
v___x_641_ = v___x_637_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_binderName_639_);
v___x_641_ = v_reuseFailAlloc_642_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
return v___x_641_;
}
}
}
else
{
uint8_t v___x_644_; 
lean_dec(v___x_634_);
v___x_644_ = lean_unbox(v_a_599_);
if (v___x_644_ == 0)
{
lean_object* v_paramsPure_645_; 
v_paramsPure_645_ = lean_ctor_get(v_lctx_594_, 0);
lean_inc_ref(v_paramsPure_645_);
v___y_618_ = v_paramsPure_645_;
goto v___jp_617_;
}
else
{
lean_object* v_paramsImpure_646_; 
v_paramsImpure_646_ = lean_ctor_get(v_lctx_594_, 1);
lean_inc_ref(v_paramsImpure_646_);
v___y_618_ = v_paramsImpure_646_;
goto v___jp_617_;
}
}
}
}
}
else
{
lean_object* v_a_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_658_; 
lean_del_object(v___x_596_);
lean_dec_ref(v_lctx_594_);
lean_dec(v_fvarId_587_);
v_a_651_ = lean_ctor_get(v___x_598_, 0);
v_isSharedCheck_658_ = !lean_is_exclusive(v___x_598_);
if (v_isSharedCheck_658_ == 0)
{
v___x_653_ = v___x_598_;
v_isShared_654_ = v_isSharedCheck_658_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_a_651_);
lean_dec(v___x_598_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_658_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v___x_656_; 
if (v_isShared_654_ == 0)
{
v___x_656_ = v___x_653_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v_a_651_);
v___x_656_ = v_reuseFailAlloc_657_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
return v___x_656_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getBinderName___boxed(lean_object* v_fvarId_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_){
_start:
{
lean_object* v_res_667_; 
v_res_667_ = l_Lean_Compiler_LCNF_getBinderName(v_fvarId_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_);
lean_dec(v_a_665_);
lean_dec_ref(v_a_664_);
lean_dec(v_a_663_);
lean_dec_ref(v_a_662_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___redArg(uint8_t v_pu_668_, lean_object* v_fvarId_669_, lean_object* v_a_670_){
_start:
{
lean_object* v___x_672_; lean_object* v___y_674_; 
v___x_672_ = lean_st_ref_get(v_a_670_);
if (v_pu_668_ == 0)
{
lean_object* v_lctx_677_; lean_object* v_paramsPure_678_; 
v_lctx_677_ = lean_ctor_get(v___x_672_, 0);
lean_inc_ref(v_lctx_677_);
lean_dec(v___x_672_);
v_paramsPure_678_ = lean_ctor_get(v_lctx_677_, 0);
lean_inc_ref(v_paramsPure_678_);
lean_dec_ref(v_lctx_677_);
v___y_674_ = v_paramsPure_678_;
goto v___jp_673_;
}
else
{
lean_object* v_lctx_679_; lean_object* v_paramsImpure_680_; 
v_lctx_679_ = lean_ctor_get(v___x_672_, 0);
lean_inc_ref(v_lctx_679_);
lean_dec(v___x_672_);
v_paramsImpure_680_ = lean_ctor_get(v_lctx_679_, 1);
lean_inc_ref(v_paramsImpure_680_);
lean_dec_ref(v_lctx_679_);
v___y_674_ = v_paramsImpure_680_;
goto v___jp_673_;
}
v___jp_673_:
{
lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_675_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_674_, v_fvarId_669_);
lean_dec_ref(v___y_674_);
v___x_676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_676_, 0, v___x_675_);
return v___x_676_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___redArg___boxed(lean_object* v_pu_681_, lean_object* v_fvarId_682_, lean_object* v_a_683_, lean_object* v_a_684_){
_start:
{
uint8_t v_pu_boxed_685_; lean_object* v_res_686_; 
v_pu_boxed_685_ = lean_unbox(v_pu_681_);
v_res_686_ = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_boxed_685_, v_fvarId_682_, v_a_683_);
lean_dec(v_a_683_);
lean_dec(v_fvarId_682_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f(uint8_t v_pu_687_, lean_object* v_fvarId_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_){
_start:
{
lean_object* v___x_694_; 
v___x_694_ = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_687_, v_fvarId_688_, v_a_690_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findParam_x3f___boxed(lean_object* v_pu_695_, lean_object* v_fvarId_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_){
_start:
{
uint8_t v_pu_boxed_702_; lean_object* v_res_703_; 
v_pu_boxed_702_ = lean_unbox(v_pu_695_);
v_res_703_ = l_Lean_Compiler_LCNF_findParam_x3f(v_pu_boxed_702_, v_fvarId_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
lean_dec(v_fvarId_696_);
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t v_pu_704_, lean_object* v_fvarId_705_, lean_object* v_a_706_){
_start:
{
lean_object* v___x_708_; lean_object* v___y_710_; 
v___x_708_ = lean_st_ref_get(v_a_706_);
if (v_pu_704_ == 0)
{
lean_object* v_lctx_713_; lean_object* v_letDeclsPure_714_; 
v_lctx_713_ = lean_ctor_get(v___x_708_, 0);
lean_inc_ref(v_lctx_713_);
lean_dec(v___x_708_);
v_letDeclsPure_714_ = lean_ctor_get(v_lctx_713_, 2);
lean_inc_ref(v_letDeclsPure_714_);
lean_dec_ref(v_lctx_713_);
v___y_710_ = v_letDeclsPure_714_;
goto v___jp_709_;
}
else
{
lean_object* v_lctx_715_; lean_object* v_letDeclsImpure_716_; 
v_lctx_715_ = lean_ctor_get(v___x_708_, 0);
lean_inc_ref(v_lctx_715_);
lean_dec(v___x_708_);
v_letDeclsImpure_716_ = lean_ctor_get(v_lctx_715_, 3);
lean_inc_ref(v_letDeclsImpure_716_);
lean_dec_ref(v_lctx_715_);
v___y_710_ = v_letDeclsImpure_716_;
goto v___jp_709_;
}
v___jp_709_:
{
lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_711_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_710_, v_fvarId_705_);
lean_dec_ref(v___y_710_);
v___x_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg___boxed(lean_object* v_pu_717_, lean_object* v_fvarId_718_, lean_object* v_a_719_, lean_object* v_a_720_){
_start:
{
uint8_t v_pu_boxed_721_; lean_object* v_res_722_; 
v_pu_boxed_721_ = lean_unbox(v_pu_717_);
v_res_722_ = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_boxed_721_, v_fvarId_718_, v_a_719_);
lean_dec(v_a_719_);
lean_dec(v_fvarId_718_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f(uint8_t v_pu_723_, lean_object* v_fvarId_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_, lean_object* v_a_728_){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_723_, v_fvarId_724_, v_a_726_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetDecl_x3f___boxed(lean_object* v_pu_731_, lean_object* v_fvarId_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_){
_start:
{
uint8_t v_pu_boxed_738_; lean_object* v_res_739_; 
v_pu_boxed_738_ = lean_unbox(v_pu_731_);
v_res_739_ = l_Lean_Compiler_LCNF_findLetDecl_x3f(v_pu_boxed_738_, v_fvarId_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
lean_dec(v_a_736_);
lean_dec_ref(v_a_735_);
lean_dec(v_a_734_);
lean_dec_ref(v_a_733_);
lean_dec(v_fvarId_732_);
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t v_pu_740_, lean_object* v_fvarId_741_, lean_object* v_a_742_){
_start:
{
lean_object* v___x_744_; lean_object* v___y_746_; 
v___x_744_ = lean_st_ref_get(v_a_742_);
if (v_pu_740_ == 0)
{
lean_object* v_lctx_749_; lean_object* v_funDeclsPure_750_; 
v_lctx_749_ = lean_ctor_get(v___x_744_, 0);
lean_inc_ref(v_lctx_749_);
lean_dec(v___x_744_);
v_funDeclsPure_750_ = lean_ctor_get(v_lctx_749_, 4);
lean_inc_ref(v_funDeclsPure_750_);
lean_dec_ref(v_lctx_749_);
v___y_746_ = v_funDeclsPure_750_;
goto v___jp_745_;
}
else
{
lean_object* v_lctx_751_; lean_object* v_funDeclsImpure_752_; 
v_lctx_751_ = lean_ctor_get(v___x_744_, 0);
lean_inc_ref(v_lctx_751_);
lean_dec(v___x_744_);
v_funDeclsImpure_752_ = lean_ctor_get(v_lctx_751_, 5);
lean_inc_ref(v_funDeclsImpure_752_);
lean_dec_ref(v_lctx_751_);
v___y_746_ = v_funDeclsImpure_752_;
goto v___jp_745_;
}
v___jp_745_:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v___y_746_, v_fvarId_741_);
lean_dec_ref(v___y_746_);
v___x_748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_748_, 0, v___x_747_);
return v___x_748_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg___boxed(lean_object* v_pu_753_, lean_object* v_fvarId_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
uint8_t v_pu_boxed_757_; lean_object* v_res_758_; 
v_pu_boxed_757_ = lean_unbox(v_pu_753_);
v_res_758_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_boxed_757_, v_fvarId_754_, v_a_755_);
lean_dec(v_a_755_);
lean_dec(v_fvarId_754_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f(uint8_t v_pu_759_, lean_object* v_fvarId_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_759_, v_fvarId_760_, v_a_762_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findFunDecl_x3f___boxed(lean_object* v_pu_767_, lean_object* v_fvarId_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_){
_start:
{
uint8_t v_pu_boxed_774_; lean_object* v_res_775_; 
v_pu_boxed_774_ = lean_unbox(v_pu_767_);
v_res_775_ = l_Lean_Compiler_LCNF_findFunDecl_x3f(v_pu_boxed_774_, v_fvarId_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_);
lean_dec(v_a_772_);
lean_dec_ref(v_a_771_);
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
lean_dec(v_fvarId_768_);
return v_res_775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t v_pu_776_, lean_object* v_fvarId_777_, lean_object* v_a_778_){
_start:
{
lean_object* v___x_780_; lean_object* v_a_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_801_; 
v___x_780_ = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_776_, v_fvarId_777_, v_a_778_);
v_a_781_ = lean_ctor_get(v___x_780_, 0);
v_isSharedCheck_801_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_801_ == 0)
{
v___x_783_ = v___x_780_;
v_isShared_784_ = v_isSharedCheck_801_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_a_781_);
lean_dec(v___x_780_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_801_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
if (lean_obj_tag(v_a_781_) == 1)
{
lean_object* v_val_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_796_; 
v_val_785_ = lean_ctor_get(v_a_781_, 0);
v_isSharedCheck_796_ = !lean_is_exclusive(v_a_781_);
if (v_isSharedCheck_796_ == 0)
{
v___x_787_ = v_a_781_;
v_isShared_788_ = v_isSharedCheck_796_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_val_785_);
lean_dec(v_a_781_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_796_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v_value_789_; lean_object* v___x_791_; 
v_value_789_ = lean_ctor_get(v_val_785_, 3);
lean_inc(v_value_789_);
lean_dec(v_val_785_);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 0, v_value_789_);
v___x_791_ = v___x_787_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v_value_789_);
v___x_791_ = v_reuseFailAlloc_795_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
lean_object* v___x_793_; 
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v___x_791_);
v___x_793_ = v___x_783_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v___x_791_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
}
}
else
{
lean_object* v___x_797_; lean_object* v___x_799_; 
lean_dec(v_a_781_);
v___x_797_ = lean_box(0);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v___x_797_);
v___x_799_ = v___x_783_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_797_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___redArg___boxed(lean_object* v_pu_802_, lean_object* v_fvarId_803_, lean_object* v_a_804_, lean_object* v_a_805_){
_start:
{
uint8_t v_pu_boxed_806_; lean_object* v_res_807_; 
v_pu_boxed_806_ = lean_unbox(v_pu_802_);
v_res_807_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v_pu_boxed_806_, v_fvarId_803_, v_a_804_);
lean_dec(v_a_804_);
lean_dec(v_fvarId_803_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f(uint8_t v_pu_808_, lean_object* v_fvarId_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v_pu_808_, v_fvarId_809_, v_a_811_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_findLetValue_x3f___boxed(lean_object* v_pu_816_, lean_object* v_fvarId_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_){
_start:
{
uint8_t v_pu_boxed_823_; lean_object* v_res_824_; 
v_pu_boxed_823_ = lean_unbox(v_pu_816_);
v_res_824_ = l_Lean_Compiler_LCNF_findLetValue_x3f(v_pu_boxed_823_, v_fvarId_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_);
lean_dec(v_a_821_);
lean_dec_ref(v_a_820_);
lean_dec(v_a_819_);
lean_dec_ref(v_a_818_);
lean_dec(v_fvarId_817_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___redArg(lean_object* v_fvarId_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
uint8_t v___x_833_; lean_object* v___x_834_; 
v___x_833_ = 0;
v___x_834_ = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_833_, v_fvarId_825_, v_a_826_);
if (lean_ptr_tag(v___x_834_) == 0)
{
lean_object* v_a_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_862_; 
v_a_835_ = lean_ctor_get(v___x_834_, 0);
v_isSharedCheck_862_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_862_ == 0)
{
v___x_837_ = v___x_834_;
v_isShared_838_ = v_isSharedCheck_862_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_a_835_);
lean_dec(v___x_834_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_862_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
if (lean_obj_tag(v_a_835_) == 1)
{
lean_object* v_val_839_; 
v_val_839_ = lean_ctor_get(v_a_835_, 0);
lean_inc(v_val_839_);
lean_dec_ref_known(v_a_835_, 1);
if (lean_obj_tag(v_val_839_) == 3)
{
lean_object* v_declName_840_; lean_object* v___x_841_; lean_object* v_env_848_; uint8_t v___x_849_; lean_object* v___x_850_; 
v_declName_840_ = lean_ctor_get(v_val_839_, 0);
lean_inc(v_declName_840_);
lean_dec_ref_known(v_val_839_, 3);
v___x_841_ = lean_st_ref_get(v_a_827_);
v_env_848_ = lean_ctor_get(v___x_841_, 0);
lean_inc_ref(v_env_848_);
lean_dec(v___x_841_);
v___x_849_ = 0;
v___x_850_ = l_Lean_Environment_find_x3f(v_env_848_, v_declName_840_, v___x_849_);
lean_dec(v_declName_840_);
lean_dec_ref(v_env_848_);
if (lean_obj_tag(v___x_850_) == 1)
{
lean_object* v_val_851_; 
v_val_851_ = lean_ctor_get(v___x_850_, 0);
lean_inc(v_val_851_);
lean_dec_ref_known(v___x_850_, 1);
if (lean_obj_tag(v_val_851_) == 6)
{
lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_860_; 
lean_del_object(v___x_837_);
v_isSharedCheck_860_ = !lean_is_exclusive(v_val_851_);
if (v_isSharedCheck_860_ == 0)
{
lean_object* v_unused_861_; 
v_unused_861_ = lean_ctor_get(v_val_851_, 0);
lean_dec(v_unused_861_);
v___x_853_ = v_val_851_;
v_isShared_854_ = v_isSharedCheck_860_;
goto v_resetjp_852_;
}
else
{
lean_dec(v_val_851_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_860_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
uint8_t v___x_855_; lean_object* v___x_856_; lean_object* v___x_858_; 
v___x_855_ = 1;
v___x_856_ = lean_box(v___x_855_);
if (v_isShared_854_ == 0)
{
lean_ctor_set_tag(v___x_853_, 0);
lean_ctor_set(v___x_853_, 0, v___x_856_);
v___x_858_ = v___x_853_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_859_; 
v_reuseFailAlloc_859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_859_, 0, v___x_856_);
v___x_858_ = v_reuseFailAlloc_859_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
return v___x_858_;
}
}
}
else
{
lean_dec(v_val_851_);
goto v___jp_842_;
}
}
else
{
lean_dec(v___x_850_);
goto v___jp_842_;
}
v___jp_842_:
{
uint8_t v___x_843_; lean_object* v___x_844_; lean_object* v___x_846_; 
v___x_843_ = 0;
v___x_844_ = lean_box(v___x_843_);
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 0, v___x_844_);
v___x_846_ = v___x_837_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_844_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
}
else
{
lean_dec(v_val_839_);
lean_del_object(v___x_837_);
goto v___jp_829_;
}
}
else
{
lean_del_object(v___x_837_);
lean_dec(v_a_835_);
goto v___jp_829_;
}
}
}
else
{
lean_object* v_a_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_870_; 
v_a_863_ = lean_ctor_get(v___x_834_, 0);
v_isSharedCheck_870_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_870_ == 0)
{
v___x_865_ = v___x_834_;
v_isShared_866_ = v_isSharedCheck_870_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_a_863_);
lean_dec(v___x_834_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_870_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v___x_868_; 
if (v_isShared_866_ == 0)
{
v___x_868_ = v___x_865_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_a_863_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
return v___x_868_;
}
}
}
v___jp_829_:
{
uint8_t v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_830_ = 0;
v___x_831_ = lean_box(v___x_830_);
v___x_832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
return v___x_832_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___redArg___boxed(lean_object* v_fvarId_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l_Lean_Compiler_LCNF_isConstructorApp___redArg(v_fvarId_871_, v_a_872_, v_a_873_);
lean_dec(v_a_873_);
lean_dec(v_a_872_);
lean_dec(v_fvarId_871_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp(lean_object* v_fvarId_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Lean_Compiler_LCNF_isConstructorApp___redArg(v_fvarId_876_, v_a_878_, v_a_880_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isConstructorApp___boxed(lean_object* v_fvarId_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_){
_start:
{
lean_object* v_res_889_; 
v_res_889_ = l_Lean_Compiler_LCNF_isConstructorApp(v_fvarId_883_, v_a_884_, v_a_885_, v_a_886_, v_a_887_);
lean_dec(v_a_887_);
lean_dec_ref(v_a_886_);
lean_dec(v_a_885_);
lean_dec_ref(v_a_884_);
lean_dec(v_fvarId_883_);
return v_res_889_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(lean_object* v_arg_890_, lean_object* v_a_891_, lean_object* v_a_892_){
_start:
{
if (lean_obj_tag(v_arg_890_) == 1)
{
lean_object* v_fvarId_894_; lean_object* v___x_895_; 
v_fvarId_894_ = lean_ctor_get(v_arg_890_, 0);
v___x_895_ = l_Lean_Compiler_LCNF_isConstructorApp___redArg(v_fvarId_894_, v_a_891_, v_a_892_);
return v___x_895_;
}
else
{
uint8_t v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_896_ = 0;
v___x_897_ = lean_box(v___x_896_);
v___x_898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_898_, 0, v___x_897_);
return v___x_898_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg___boxed(lean_object* v_arg_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v_res_903_; 
v_res_903_ = l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(v_arg_899_, v_a_900_, v_a_901_);
lean_dec(v_a_901_);
lean_dec(v_a_900_);
lean_dec(v_arg_899_);
return v_res_903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp(uint8_t v_pu_904_, lean_object* v_arg_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_){
_start:
{
lean_object* v___x_911_; 
v___x_911_ = l_Lean_Compiler_LCNF_Arg_isConstructorApp___redArg(v_arg_905_, v_a_907_, v_a_909_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_isConstructorApp___boxed(lean_object* v_pu_912_, lean_object* v_arg_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_){
_start:
{
uint8_t v_pu_boxed_919_; lean_object* v_res_920_; 
v_pu_boxed_919_ = lean_unbox(v_pu_912_);
v_res_920_ = l_Lean_Compiler_LCNF_Arg_isConstructorApp(v_pu_boxed_919_, v_arg_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_);
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
lean_dec(v_a_915_);
lean_dec_ref(v_a_914_);
lean_dec(v_arg_913_);
return v_res_920_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getParam___closed__1(void){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_922_ = ((lean_object*)(l_Lean_Compiler_LCNF_getParam___closed__0));
v___x_923_ = l_Lean_stringToMessageData(v___x_922_);
return v___x_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getParam(uint8_t v_pu_924_, lean_object* v_fvarId_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_){
_start:
{
lean_object* v___x_931_; lean_object* v_a_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_944_; 
v___x_931_ = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v_pu_924_, v_fvarId_925_, v_a_927_);
v_a_932_ = lean_ctor_get(v___x_931_, 0);
v_isSharedCheck_944_ = !lean_is_exclusive(v___x_931_);
if (v_isSharedCheck_944_ == 0)
{
v___x_934_ = v___x_931_;
v_isShared_935_ = v_isSharedCheck_944_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_a_932_);
lean_dec(v___x_931_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_944_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
if (lean_obj_tag(v_a_932_) == 1)
{
lean_object* v_val_936_; lean_object* v___x_938_; 
lean_dec(v_fvarId_925_);
v_val_936_ = lean_ctor_get(v_a_932_, 0);
lean_inc(v_val_936_);
lean_dec_ref_known(v_a_932_, 1);
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 0, v_val_936_);
v___x_938_ = v___x_934_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_val_936_);
v___x_938_ = v_reuseFailAlloc_939_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
return v___x_938_;
}
}
else
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
lean_del_object(v___x_934_);
lean_dec(v_a_932_);
v___x_940_ = lean_obj_once(&l_Lean_Compiler_LCNF_getParam___closed__1, &l_Lean_Compiler_LCNF_getParam___closed__1_once, _init_l_Lean_Compiler_LCNF_getParam___closed__1);
v___x_941_ = l_Lean_MessageData_ofName(v_fvarId_925_);
v___x_942_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_942_, 0, v___x_940_);
lean_ctor_set(v___x_942_, 1, v___x_941_);
v___x_943_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_942_, v_a_926_, v_a_927_, v_a_928_, v_a_929_);
return v___x_943_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getParam___boxed(lean_object* v_pu_945_, lean_object* v_fvarId_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_){
_start:
{
uint8_t v_pu_boxed_952_; lean_object* v_res_953_; 
v_pu_boxed_952_ = lean_unbox(v_pu_945_);
v_res_953_ = l_Lean_Compiler_LCNF_getParam(v_pu_boxed_952_, v_fvarId_946_, v_a_947_, v_a_948_, v_a_949_, v_a_950_);
lean_dec(v_a_950_);
lean_dec_ref(v_a_949_);
lean_dec(v_a_948_);
lean_dec_ref(v_a_947_);
return v_res_953_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getLetDecl___closed__1(void){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = ((lean_object*)(l_Lean_Compiler_LCNF_getLetDecl___closed__0));
v___x_956_ = l_Lean_stringToMessageData(v___x_955_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getLetDecl(uint8_t v_pu_957_, lean_object* v_fvarId_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_){
_start:
{
lean_object* v___x_964_; lean_object* v_a_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_977_; 
v___x_964_ = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v_pu_957_, v_fvarId_958_, v_a_960_);
v_a_965_ = lean_ctor_get(v___x_964_, 0);
v_isSharedCheck_977_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_977_ == 0)
{
v___x_967_ = v___x_964_;
v_isShared_968_ = v_isSharedCheck_977_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_a_965_);
lean_dec(v___x_964_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_977_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
if (lean_obj_tag(v_a_965_) == 1)
{
lean_object* v_val_969_; lean_object* v___x_971_; 
lean_dec(v_fvarId_958_);
v_val_969_ = lean_ctor_get(v_a_965_, 0);
lean_inc(v_val_969_);
lean_dec_ref_known(v_a_965_, 1);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 0, v_val_969_);
v___x_971_ = v___x_967_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v_val_969_);
v___x_971_ = v_reuseFailAlloc_972_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
return v___x_971_;
}
}
else
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; 
lean_del_object(v___x_967_);
lean_dec(v_a_965_);
v___x_973_ = lean_obj_once(&l_Lean_Compiler_LCNF_getLetDecl___closed__1, &l_Lean_Compiler_LCNF_getLetDecl___closed__1_once, _init_l_Lean_Compiler_LCNF_getLetDecl___closed__1);
v___x_974_ = l_Lean_MessageData_ofName(v_fvarId_958_);
v___x_975_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_975_, 0, v___x_973_);
lean_ctor_set(v___x_975_, 1, v___x_974_);
v___x_976_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_975_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
return v___x_976_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getLetDecl___boxed(lean_object* v_pu_978_, lean_object* v_fvarId_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_){
_start:
{
uint8_t v_pu_boxed_985_; lean_object* v_res_986_; 
v_pu_boxed_985_ = lean_unbox(v_pu_978_);
v_res_986_ = l_Lean_Compiler_LCNF_getLetDecl(v_pu_boxed_985_, v_fvarId_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_);
lean_dec(v_a_983_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_981_);
lean_dec_ref(v_a_980_);
return v_res_986_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_getFunDecl___closed__1(void){
_start:
{
lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_988_ = ((lean_object*)(l_Lean_Compiler_LCNF_getFunDecl___closed__0));
v___x_989_ = l_Lean_stringToMessageData(v___x_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getFunDecl(uint8_t v_pu_990_, lean_object* v_fvarId_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_){
_start:
{
lean_object* v___x_997_; lean_object* v_a_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1010_; 
v___x_997_ = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v_pu_990_, v_fvarId_991_, v_a_993_);
v_a_998_ = lean_ctor_get(v___x_997_, 0);
v_isSharedCheck_1010_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1010_ == 0)
{
v___x_1000_ = v___x_997_;
v_isShared_1001_ = v_isSharedCheck_1010_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_a_998_);
lean_dec(v___x_997_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1010_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
if (lean_obj_tag(v_a_998_) == 1)
{
lean_object* v_val_1002_; lean_object* v___x_1004_; 
lean_dec(v_fvarId_991_);
v_val_1002_ = lean_ctor_get(v_a_998_, 0);
lean_inc(v_val_1002_);
lean_dec_ref_known(v_a_998_, 1);
if (v_isShared_1001_ == 0)
{
lean_ctor_set(v___x_1000_, 0, v_val_1002_);
v___x_1004_ = v___x_1000_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v_val_1002_);
v___x_1004_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
return v___x_1004_;
}
}
else
{
lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; 
lean_del_object(v___x_1000_);
lean_dec(v_a_998_);
v___x_1006_ = lean_obj_once(&l_Lean_Compiler_LCNF_getFunDecl___closed__1, &l_Lean_Compiler_LCNF_getFunDecl___closed__1_once, _init_l_Lean_Compiler_LCNF_getFunDecl___closed__1);
v___x_1007_ = l_Lean_MessageData_ofName(v_fvarId_991_);
v___x_1008_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1006_);
lean_ctor_set(v___x_1008_, 1, v___x_1007_);
v___x_1009_ = l_Lean_throwError___at___00Lean_Compiler_LCNF_getType_spec__1___redArg(v___x_1008_, v_a_992_, v_a_993_, v_a_994_, v_a_995_);
return v___x_1009_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getFunDecl___boxed(lean_object* v_pu_1011_, lean_object* v_fvarId_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_){
_start:
{
uint8_t v_pu_boxed_1018_; lean_object* v_res_1019_; 
v_pu_boxed_1018_ = lean_unbox(v_pu_1011_);
v_res_1019_ = l_Lean_Compiler_LCNF_getFunDecl(v_pu_boxed_1018_, v_fvarId_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_);
lean_dec(v_a_1016_);
lean_dec_ref(v_a_1015_);
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___redArg(lean_object* v_f_1020_, lean_object* v_a_1021_){
_start:
{
lean_object* v___x_1023_; lean_object* v_lctx_1024_; lean_object* v_nextIdx_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1036_; 
v___x_1023_ = lean_st_ref_take(v_a_1021_);
v_lctx_1024_ = lean_ctor_get(v___x_1023_, 0);
v_nextIdx_1025_ = lean_ctor_get(v___x_1023_, 1);
v_isSharedCheck_1036_ = !lean_is_exclusive(v___x_1023_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_1027_ = v___x_1023_;
v_isShared_1028_ = v_isSharedCheck_1036_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_nextIdx_1025_);
lean_inc(v_lctx_1024_);
lean_dec(v___x_1023_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1036_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1032_; 
v___x_1029_ = lean_box(0);
v___x_1030_ = lean_apply_1(v_f_1020_, v_lctx_1024_);
if (v_isShared_1028_ == 0)
{
lean_ctor_set(v___x_1027_, 0, v___x_1030_);
v___x_1032_ = v___x_1027_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v___x_1030_);
lean_ctor_set(v_reuseFailAlloc_1035_, 1, v_nextIdx_1025_);
v___x_1032_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = lean_st_ref_put(v_a_1021_, v___x_1032_);
v___x_1034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1034_, 0, v___x_1029_);
return v___x_1034_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___redArg___boxed(lean_object* v_f_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l_Lean_Compiler_LCNF_modifyLCtx___redArg(v_f_1037_, v_a_1038_);
lean_dec(v_a_1038_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx(lean_object* v_f_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_){
_start:
{
lean_object* v___x_1047_; lean_object* v_lctx_1048_; lean_object* v_nextIdx_1049_; lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1060_; 
v___x_1047_ = lean_st_ref_take(v_a_1043_);
v_lctx_1048_ = lean_ctor_get(v___x_1047_, 0);
v_nextIdx_1049_ = lean_ctor_get(v___x_1047_, 1);
v_isSharedCheck_1060_ = !lean_is_exclusive(v___x_1047_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1051_ = v___x_1047_;
v_isShared_1052_ = v_isSharedCheck_1060_;
goto v_resetjp_1050_;
}
else
{
lean_inc(v_nextIdx_1049_);
lean_inc(v_lctx_1048_);
lean_dec(v___x_1047_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1060_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1056_; 
v___x_1053_ = lean_box(0);
v___x_1054_ = lean_apply_1(v_f_1041_, v_lctx_1048_);
if (v_isShared_1052_ == 0)
{
lean_ctor_set(v___x_1051_, 0, v___x_1054_);
v___x_1056_ = v___x_1051_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1054_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v_nextIdx_1049_);
v___x_1056_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1057_ = lean_st_ref_put(v_a_1043_, v___x_1056_);
v___x_1058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1053_);
return v___x_1058_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_modifyLCtx___boxed(lean_object* v_f_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l_Lean_Compiler_LCNF_modifyLCtx(v_f_1061_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_);
lean_dec(v_a_1065_);
lean_dec_ref(v_a_1064_);
lean_dec(v_a_1063_);
lean_dec_ref(v_a_1062_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t v_pu_1068_, lean_object* v_decl_1069_, lean_object* v_a_1070_){
_start:
{
lean_object* v___x_1072_; lean_object* v_lctx_1073_; lean_object* v_nextIdx_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1085_; 
v___x_1072_ = lean_st_ref_take(v_a_1070_);
v_lctx_1073_ = lean_ctor_get(v___x_1072_, 0);
v_nextIdx_1074_ = lean_ctor_get(v___x_1072_, 1);
v_isSharedCheck_1085_ = !lean_is_exclusive(v___x_1072_);
if (v_isSharedCheck_1085_ == 0)
{
v___x_1076_ = v___x_1072_;
v_isShared_1077_ = v_isSharedCheck_1085_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_nextIdx_1074_);
lean_inc(v_lctx_1073_);
lean_dec(v___x_1072_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1085_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1081_; 
v___x_1078_ = lean_box(0);
v___x_1079_ = l_Lean_Compiler_LCNF_LCtx_eraseLetDecl(v_pu_1068_, v_lctx_1073_, v_decl_1069_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 0, v___x_1079_);
v___x_1081_ = v___x_1076_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___x_1079_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v_nextIdx_1074_);
v___x_1081_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1082_ = lean_st_ref_put(v_a_1070_, v___x_1081_);
v___x_1083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1078_);
return v___x_1083_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___redArg___boxed(lean_object* v_pu_1086_, lean_object* v_decl_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
uint8_t v_pu_boxed_1090_; lean_object* v_res_1091_; 
v_pu_boxed_1090_ = lean_unbox(v_pu_1086_);
v_res_1091_ = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_boxed_1090_, v_decl_1087_, v_a_1088_);
lean_dec(v_a_1088_);
lean_dec_ref(v_decl_1087_);
return v_res_1091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl(uint8_t v_pu_1092_, lean_object* v_decl_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v___x_1099_; 
v___x_1099_ = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_1092_, v_decl_1093_, v_a_1095_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseLetDecl___boxed(lean_object* v_pu_1100_, lean_object* v_decl_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_){
_start:
{
uint8_t v_pu_boxed_1107_; lean_object* v_res_1108_; 
v_pu_boxed_1107_ = lean_unbox(v_pu_1100_);
v_res_1108_ = l_Lean_Compiler_LCNF_eraseLetDecl(v_pu_boxed_1107_, v_decl_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_);
lean_dec(v_a_1105_);
lean_dec_ref(v_a_1104_);
lean_dec(v_a_1103_);
lean_dec_ref(v_a_1102_);
lean_dec_ref(v_decl_1101_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t v_pu_1109_, lean_object* v_decl_1110_, uint8_t v_recursive_1111_, lean_object* v_a_1112_){
_start:
{
lean_object* v___x_1114_; lean_object* v_lctx_1115_; lean_object* v_nextIdx_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1127_; 
v___x_1114_ = lean_st_ref_take(v_a_1112_);
v_lctx_1115_ = lean_ctor_get(v___x_1114_, 0);
v_nextIdx_1116_ = lean_ctor_get(v___x_1114_, 1);
v_isSharedCheck_1127_ = !lean_is_exclusive(v___x_1114_);
if (v_isSharedCheck_1127_ == 0)
{
v___x_1118_ = v___x_1114_;
v_isShared_1119_ = v_isSharedCheck_1127_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_nextIdx_1116_);
lean_inc(v_lctx_1115_);
lean_dec(v___x_1114_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1127_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1123_; 
v___x_1120_ = lean_box(0);
v___x_1121_ = l_Lean_Compiler_LCNF_LCtx_eraseFunDecl(v_pu_1109_, v_lctx_1115_, v_decl_1110_, v_recursive_1111_);
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 0, v___x_1121_);
v___x_1123_ = v___x_1118_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v___x_1121_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v_nextIdx_1116_);
v___x_1123_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1124_ = lean_st_ref_put(v_a_1112_, v___x_1123_);
v___x_1125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1125_, 0, v___x_1120_);
return v___x_1125_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___redArg___boxed(lean_object* v_pu_1128_, lean_object* v_decl_1129_, lean_object* v_recursive_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_){
_start:
{
uint8_t v_pu_boxed_1133_; uint8_t v_recursive_boxed_1134_; lean_object* v_res_1135_; 
v_pu_boxed_1133_ = lean_unbox(v_pu_1128_);
v_recursive_boxed_1134_ = lean_unbox(v_recursive_1130_);
v_res_1135_ = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_boxed_1133_, v_decl_1129_, v_recursive_boxed_1134_, v_a_1131_);
lean_dec(v_a_1131_);
lean_dec_ref(v_decl_1129_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl(uint8_t v_pu_1136_, lean_object* v_decl_1137_, uint8_t v_recursive_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_1136_, v_decl_1137_, v_recursive_1138_, v_a_1140_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseFunDecl___boxed(lean_object* v_pu_1145_, lean_object* v_decl_1146_, lean_object* v_recursive_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_){
_start:
{
uint8_t v_pu_boxed_1153_; uint8_t v_recursive_boxed_1154_; lean_object* v_res_1155_; 
v_pu_boxed_1153_ = lean_unbox(v_pu_1145_);
v_recursive_boxed_1154_ = lean_unbox(v_recursive_1147_);
v_res_1155_ = l_Lean_Compiler_LCNF_eraseFunDecl(v_pu_boxed_1153_, v_decl_1146_, v_recursive_boxed_1154_, v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_);
lean_dec(v_a_1151_);
lean_dec_ref(v_a_1150_);
lean_dec(v_a_1149_);
lean_dec_ref(v_a_1148_);
lean_dec_ref(v_decl_1146_);
return v_res_1155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t v_pu_1156_, lean_object* v_code_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v___x_1160_; lean_object* v_lctx_1161_; lean_object* v_nextIdx_1162_; lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1173_; 
v___x_1160_ = lean_st_ref_take(v_a_1158_);
v_lctx_1161_ = lean_ctor_get(v___x_1160_, 0);
v_nextIdx_1162_ = lean_ctor_get(v___x_1160_, 1);
v_isSharedCheck_1173_ = !lean_is_exclusive(v___x_1160_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_1164_ = v___x_1160_;
v_isShared_1165_ = v_isSharedCheck_1173_;
goto v_resetjp_1163_;
}
else
{
lean_inc(v_nextIdx_1162_);
lean_inc(v_lctx_1161_);
lean_dec(v___x_1160_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1173_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1169_; 
v___x_1166_ = lean_box(0);
v___x_1167_ = l_Lean_Compiler_LCNF_LCtx_eraseCode(v_pu_1156_, v_code_1157_, v_lctx_1161_);
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 0, v___x_1167_);
v___x_1169_ = v___x_1164_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1167_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_nextIdx_1162_);
v___x_1169_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1170_ = lean_st_ref_put(v_a_1158_, v___x_1169_);
v___x_1171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1166_);
return v___x_1171_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg___boxed(lean_object* v_pu_1174_, lean_object* v_code_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_){
_start:
{
uint8_t v_pu_boxed_1178_; lean_object* v_res_1179_; 
v_pu_boxed_1178_ = lean_unbox(v_pu_1174_);
v_res_1179_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v_pu_boxed_1178_, v_code_1175_, v_a_1176_);
lean_dec(v_a_1176_);
lean_dec_ref(v_code_1175_);
return v_res_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode(uint8_t v_pu_1180_, lean_object* v_code_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_){
_start:
{
lean_object* v___x_1187_; 
v___x_1187_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v_pu_1180_, v_code_1181_, v_a_1183_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCode___boxed(lean_object* v_pu_1188_, lean_object* v_code_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_){
_start:
{
uint8_t v_pu_boxed_1195_; lean_object* v_res_1196_; 
v_pu_boxed_1195_ = lean_unbox(v_pu_1188_);
v_res_1196_ = l_Lean_Compiler_LCNF_eraseCode(v_pu_boxed_1195_, v_code_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_);
lean_dec(v_a_1193_);
lean_dec_ref(v_a_1192_);
lean_dec(v_a_1191_);
lean_dec_ref(v_a_1190_);
lean_dec_ref(v_code_1189_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t v_pu_1197_, lean_object* v_param_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v___x_1201_; lean_object* v_lctx_1202_; lean_object* v_nextIdx_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1214_; 
v___x_1201_ = lean_st_ref_take(v_a_1199_);
v_lctx_1202_ = lean_ctor_get(v___x_1201_, 0);
v_nextIdx_1203_ = lean_ctor_get(v___x_1201_, 1);
v_isSharedCheck_1214_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1214_ == 0)
{
v___x_1205_ = v___x_1201_;
v_isShared_1206_ = v_isSharedCheck_1214_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_nextIdx_1203_);
lean_inc(v_lctx_1202_);
lean_dec(v___x_1201_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1214_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1210_; 
v___x_1207_ = lean_box(0);
v___x_1208_ = l_Lean_Compiler_LCNF_LCtx_eraseParam(v_pu_1197_, v_lctx_1202_, v_param_1198_);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 0, v___x_1208_);
v___x_1210_ = v___x_1205_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v___x_1208_);
lean_ctor_set(v_reuseFailAlloc_1213_, 1, v_nextIdx_1203_);
v___x_1210_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = lean_st_ref_put(v_a_1199_, v___x_1210_);
v___x_1212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1212_, 0, v___x_1207_);
return v___x_1212_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg___boxed(lean_object* v_pu_1215_, lean_object* v_param_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_){
_start:
{
uint8_t v_pu_boxed_1219_; lean_object* v_res_1220_; 
v_pu_boxed_1219_ = lean_unbox(v_pu_1215_);
v_res_1220_ = l_Lean_Compiler_LCNF_eraseParam___redArg(v_pu_boxed_1219_, v_param_1216_, v_a_1217_);
lean_dec(v_a_1217_);
lean_dec_ref(v_param_1216_);
return v_res_1220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam(uint8_t v_pu_1221_, lean_object* v_param_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v___x_1228_; 
v___x_1228_ = l_Lean_Compiler_LCNF_eraseParam___redArg(v_pu_1221_, v_param_1222_, v_a_1224_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParam___boxed(lean_object* v_pu_1229_, lean_object* v_param_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_){
_start:
{
uint8_t v_pu_boxed_1236_; lean_object* v_res_1237_; 
v_pu_boxed_1236_ = lean_unbox(v_pu_1229_);
v_res_1237_ = l_Lean_Compiler_LCNF_eraseParam(v_pu_boxed_1236_, v_param_1230_, v_a_1231_, v_a_1232_, v_a_1233_, v_a_1234_);
lean_dec(v_a_1234_);
lean_dec_ref(v_a_1233_);
lean_dec(v_a_1232_);
lean_dec_ref(v_a_1231_);
lean_dec_ref(v_param_1230_);
return v_res_1237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t v_pu_1238_, lean_object* v_params_1239_, lean_object* v_a_1240_){
_start:
{
lean_object* v___x_1242_; lean_object* v_lctx_1243_; lean_object* v_nextIdx_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1255_; 
v___x_1242_ = lean_st_ref_take(v_a_1240_);
v_lctx_1243_ = lean_ctor_get(v___x_1242_, 0);
v_nextIdx_1244_ = lean_ctor_get(v___x_1242_, 1);
v_isSharedCheck_1255_ = !lean_is_exclusive(v___x_1242_);
if (v_isSharedCheck_1255_ == 0)
{
v___x_1246_ = v___x_1242_;
v_isShared_1247_ = v_isSharedCheck_1255_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_nextIdx_1244_);
lean_inc(v_lctx_1243_);
lean_dec(v___x_1242_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1255_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1251_; 
v___x_1248_ = lean_box(0);
v___x_1249_ = l_Lean_Compiler_LCNF_LCtx_eraseParams(v_pu_1238_, v_lctx_1243_, v_params_1239_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 0, v___x_1249_);
v___x_1251_ = v___x_1246_;
goto v_reusejp_1250_;
}
else
{
lean_object* v_reuseFailAlloc_1254_; 
v_reuseFailAlloc_1254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1254_, 0, v___x_1249_);
lean_ctor_set(v_reuseFailAlloc_1254_, 1, v_nextIdx_1244_);
v___x_1251_ = v_reuseFailAlloc_1254_;
goto v_reusejp_1250_;
}
v_reusejp_1250_:
{
lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1252_ = lean_st_ref_put(v_a_1240_, v___x_1251_);
v___x_1253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1248_);
return v___x_1253_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___redArg___boxed(lean_object* v_pu_1256_, lean_object* v_params_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_){
_start:
{
uint8_t v_pu_boxed_1260_; lean_object* v_res_1261_; 
v_pu_boxed_1260_ = lean_unbox(v_pu_1256_);
v_res_1261_ = l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_boxed_1260_, v_params_1257_, v_a_1258_);
lean_dec(v_a_1258_);
lean_dec_ref(v_params_1257_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams(uint8_t v_pu_1262_, lean_object* v_params_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_){
_start:
{
lean_object* v___x_1269_; 
v___x_1269_ = l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_1262_, v_params_1263_, v_a_1265_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseParams___boxed(lean_object* v_pu_1270_, lean_object* v_params_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_){
_start:
{
uint8_t v_pu_boxed_1277_; lean_object* v_res_1278_; 
v_pu_boxed_1277_ = lean_unbox(v_pu_1270_);
v_res_1278_ = l_Lean_Compiler_LCNF_eraseParams(v_pu_boxed_1277_, v_params_1271_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_);
lean_dec(v_a_1275_);
lean_dec_ref(v_a_1274_);
lean_dec(v_a_1273_);
lean_dec_ref(v_a_1272_);
lean_dec_ref(v_params_1271_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(uint8_t v_pu_1279_, lean_object* v_decl_1280_, lean_object* v_a_1281_){
_start:
{
switch(lean_ptr_tag(v_decl_1280_))
{
case 0:
{
lean_object* v_decl_1283_; lean_object* v___x_1284_; 
v_decl_1283_ = lean_ctor_get(v_decl_1280_, 0);
v___x_1284_ = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v_pu_1279_, v_decl_1283_, v_a_1281_);
return v___x_1284_;
}
case 1:
{
lean_object* v_decl_1285_; uint8_t v___x_1286_; lean_object* v___x_1287_; 
v_decl_1285_ = lean_ctor_get(v_decl_1280_, 0);
v___x_1286_ = 1;
v___x_1287_ = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_1279_, v_decl_1285_, v___x_1286_, v_a_1281_);
return v___x_1287_;
}
case 2:
{
lean_object* v_decl_1288_; uint8_t v___x_1289_; lean_object* v___x_1290_; 
v_decl_1288_ = lean_ctor_get(v_decl_1280_, 0);
v___x_1289_ = 1;
v___x_1290_ = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v_pu_1279_, v_decl_1288_, v___x_1289_, v_a_1281_);
return v___x_1290_;
}
case 10:
{
lean_object* v_results_1291_; lean_object* v___x_1292_; 
v_results_1291_ = lean_ctor_get(v_decl_1280_, 0);
v___x_1292_ = l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_1279_, v_results_1291_, v_a_1281_);
return v___x_1292_;
}
default: 
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1293_ = lean_box(0);
v___x_1294_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
return v___x_1294_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___redArg___boxed(lean_object* v_pu_1295_, lean_object* v_decl_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_){
_start:
{
uint8_t v_pu_boxed_1299_; lean_object* v_res_1300_; 
v_pu_boxed_1299_ = lean_unbox(v_pu_1295_);
v_res_1300_ = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v_pu_boxed_1299_, v_decl_1296_, v_a_1297_);
lean_dec(v_a_1297_);
lean_dec_ref(v_decl_1296_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl(uint8_t v_pu_1301_, lean_object* v_decl_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_){
_start:
{
lean_object* v___x_1308_; 
v___x_1308_ = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v_pu_1301_, v_decl_1302_, v_a_1304_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecl___boxed(lean_object* v_pu_1309_, lean_object* v_decl_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_){
_start:
{
uint8_t v_pu_boxed_1316_; lean_object* v_res_1317_; 
v_pu_boxed_1316_ = lean_unbox(v_pu_1309_);
v_res_1317_ = l_Lean_Compiler_LCNF_eraseCodeDecl(v_pu_boxed_1316_, v_decl_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_);
lean_dec(v_a_1314_);
lean_dec_ref(v_a_1313_);
lean_dec(v_a_1312_);
lean_dec_ref(v_a_1311_);
lean_dec_ref(v_decl_1310_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(uint8_t v_pu_1318_, lean_object* v_as_1319_, size_t v_i_1320_, size_t v_stop_1321_, lean_object* v_b_1322_, lean_object* v___y_1323_){
_start:
{
uint8_t v___x_1325_; 
v___x_1325_ = lean_usize_dec_eq(v_i_1320_, v_stop_1321_);
if (v___x_1325_ == 0)
{
lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1326_ = lean_array_uget_borrowed(v_as_1319_, v_i_1320_);
v___x_1327_ = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v_pu_1318_, v___x_1326_, v___y_1323_);
if (lean_ptr_tag(v___x_1327_) == 0)
{
lean_object* v_a_1328_; size_t v___x_1329_; size_t v___x_1330_; 
v_a_1328_ = lean_ctor_get(v___x_1327_, 0);
lean_inc(v_a_1328_);
lean_dec_ref_known(v___x_1327_, 1);
v___x_1329_ = ((size_t)1ULL);
v___x_1330_ = lean_usize_add(v_i_1320_, v___x_1329_);
v_i_1320_ = v___x_1330_;
v_b_1322_ = v_a_1328_;
goto _start;
}
else
{
return v___x_1327_;
}
}
else
{
lean_object* v___x_1332_; 
v___x_1332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1332_, 0, v_b_1322_);
return v___x_1332_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg___boxed(lean_object* v_pu_1333_, lean_object* v_as_1334_, lean_object* v_i_1335_, lean_object* v_stop_1336_, lean_object* v_b_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
uint8_t v_pu_boxed_1340_; size_t v_i_boxed_1341_; size_t v_stop_boxed_1342_; lean_object* v_res_1343_; 
v_pu_boxed_1340_ = lean_unbox(v_pu_1333_);
v_i_boxed_1341_ = lean_unbox_usize(v_i_1335_);
lean_dec(v_i_1335_);
v_stop_boxed_1342_ = lean_unbox_usize(v_stop_1336_);
lean_dec(v_stop_1336_);
v_res_1343_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(v_pu_boxed_1340_, v_as_1334_, v_i_boxed_1341_, v_stop_boxed_1342_, v_b_1337_, v___y_1338_);
lean_dec(v___y_1338_);
lean_dec_ref(v_as_1334_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecls(uint8_t v_pu_1344_, lean_object* v_decls_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; uint8_t v___x_1354_; 
v___x_1351_ = lean_unsigned_to_nat(0u);
v___x_1352_ = lean_array_get_size(v_decls_1345_);
v___x_1353_ = lean_box(0);
v___x_1354_ = lean_nat_dec_lt(v___x_1351_, v___x_1352_);
if (v___x_1354_ == 0)
{
lean_object* v___x_1355_; 
v___x_1355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1353_);
return v___x_1355_;
}
else
{
size_t v___x_1356_; size_t v___x_1357_; lean_object* v___x_1358_; 
v___x_1356_ = ((size_t)0ULL);
v___x_1357_ = lean_usize_of_nat(v___x_1352_);
v___x_1358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(v_pu_1344_, v_decls_1345_, v___x_1356_, v___x_1357_, v___x_1353_, v_a_1347_);
return v___x_1358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseCodeDecls___boxed(lean_object* v_pu_1359_, lean_object* v_decls_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_){
_start:
{
uint8_t v_pu_boxed_1366_; lean_object* v_res_1367_; 
v_pu_boxed_1366_ = lean_unbox(v_pu_1359_);
v_res_1367_ = l_Lean_Compiler_LCNF_eraseCodeDecls(v_pu_boxed_1366_, v_decls_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
lean_dec(v_a_1364_);
lean_dec_ref(v_a_1363_);
lean_dec(v_a_1362_);
lean_dec_ref(v_a_1361_);
lean_dec_ref(v_decls_1360_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0(uint8_t v_pu_1368_, lean_object* v_as_1369_, size_t v_i_1370_, size_t v_stop_1371_, lean_object* v_b_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v___x_1378_; 
v___x_1378_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___redArg(v_pu_1368_, v_as_1369_, v_i_1370_, v_stop_1371_, v_b_1372_, v___y_1374_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0___boxed(lean_object* v_pu_1379_, lean_object* v_as_1380_, lean_object* v_i_1381_, lean_object* v_stop_1382_, lean_object* v_b_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
uint8_t v_pu_boxed_1389_; size_t v_i_boxed_1390_; size_t v_stop_boxed_1391_; lean_object* v_res_1392_; 
v_pu_boxed_1389_ = lean_unbox(v_pu_1379_);
v_i_boxed_1390_ = lean_unbox_usize(v_i_1381_);
lean_dec(v_i_1381_);
v_stop_boxed_1391_ = lean_unbox_usize(v_stop_1382_);
lean_dec(v_stop_1382_);
v_res_1392_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eraseCodeDecls_spec__0(v_pu_boxed_1389_, v_as_1380_, v_i_boxed_1390_, v_stop_boxed_1391_, v_b_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_);
lean_dec(v___y_1387_);
lean_dec_ref(v___y_1386_);
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec_ref(v_as_1380_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(lean_object* v_f_1393_, lean_object* v_v_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
if (lean_ptr_tag(v_v_1394_) == 0)
{
lean_object* v_code_1400_; lean_object* v___x_1401_; 
v_code_1400_ = lean_ctor_get(v_v_1394_, 0);
lean_inc_ref(v_code_1400_);
lean_dec_ref_known(v_v_1394_, 1);
lean_inc(v___y_1398_);
lean_inc_ref(v___y_1397_);
lean_inc(v___y_1396_);
lean_inc_ref(v___y_1395_);
v___x_1401_ = lean_apply_6(v_f_1393_, v_code_1400_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, lean_box(0));
return v___x_1401_;
}
else
{
lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1409_; 
lean_dec_ref(v_f_1393_);
v_isSharedCheck_1409_ = !lean_is_exclusive(v_v_1394_);
if (v_isSharedCheck_1409_ == 0)
{
lean_object* v_unused_1410_; 
v_unused_1410_ = lean_ctor_get(v_v_1394_, 0);
lean_dec(v_unused_1410_);
v___x_1403_ = v_v_1394_;
v_isShared_1404_ = v_isSharedCheck_1409_;
goto v_resetjp_1402_;
}
else
{
lean_dec(v_v_1394_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1409_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v___x_1405_; lean_object* v___x_1407_; 
v___x_1405_ = lean_box(0);
if (v_isShared_1404_ == 0)
{
lean_ctor_set_tag(v___x_1403_, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1405_);
v___x_1407_ = v___x_1403_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v___x_1405_);
v___x_1407_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
return v___x_1407_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg___boxed(lean_object* v_f_1411_, lean_object* v_v_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(v_f_1411_, v_v_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0(uint8_t v_pu_1419_, lean_object* v_f_1420_, lean_object* v_v_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_){
_start:
{
lean_object* v___x_1427_; 
v___x_1427_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(v_f_1420_, v_v_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_);
return v___x_1427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___boxed(lean_object* v_pu_1428_, lean_object* v_f_1429_, lean_object* v_v_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
uint8_t v_pu_boxed_1436_; lean_object* v_res_1437_; 
v_pu_boxed_1436_ = lean_unbox(v_pu_1428_);
v_res_1437_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0(v_pu_boxed_1436_, v_f_1429_, v_v_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec_ref(v___y_1431_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseDecl(uint8_t v_pu_1438_, lean_object* v_decl_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_){
_start:
{
lean_object* v_toSignature_1445_; lean_object* v_value_1446_; lean_object* v_params_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; 
v_toSignature_1445_ = lean_ctor_get(v_decl_1439_, 0);
lean_inc_ref(v_toSignature_1445_);
v_value_1446_ = lean_ctor_get(v_decl_1439_, 1);
lean_inc_ref(v_value_1446_);
lean_dec_ref(v_decl_1439_);
v_params_1447_ = lean_ctor_get(v_toSignature_1445_, 3);
lean_inc_ref(v_params_1447_);
lean_dec_ref(v_toSignature_1445_);
v___x_1448_ = l_Lean_Compiler_LCNF_eraseParams___redArg(v_pu_1438_, v_params_1447_, v_a_1441_);
lean_dec_ref(v_params_1447_);
lean_dec_ref(v___x_1448_);
v___x_1449_ = lean_box(v_pu_1438_);
v___x_1450_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_eraseCode___boxed), 7, 1);
lean_closure_set(v___x_1450_, 0, v___x_1449_);
v___x_1451_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_eraseDecl_spec__0___redArg(v___x_1450_, v_value_1446_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eraseDecl___boxed(lean_object* v_pu_1452_, lean_object* v_decl_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_){
_start:
{
uint8_t v_pu_boxed_1459_; lean_object* v_res_1460_; 
v_pu_boxed_1459_ = lean_unbox(v_pu_1452_);
v_res_1460_ = l_Lean_Compiler_LCNF_eraseDecl(v_pu_boxed_1459_, v_decl_1453_, v_a_1454_, v_a_1455_, v_a_1456_, v_a_1457_);
lean_dec(v_a_1457_);
lean_dec_ref(v_a_1456_);
lean_dec(v_a_1455_);
lean_dec_ref(v_a_1454_);
return v_res_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_erase(uint8_t v_pu_1461_, lean_object* v_decl_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = l_Lean_Compiler_LCNF_eraseDecl(v_pu_1461_, v_decl_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_erase___boxed(lean_object* v_pu_1469_, lean_object* v_decl_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_){
_start:
{
uint8_t v_pu_boxed_1476_; lean_object* v_res_1477_; 
v_pu_boxed_1476_ = lean_unbox(v_pu_1469_);
v_res_1477_ = l_Lean_Compiler_LCNF_Decl_erase(v_pu_boxed_1476_, v_decl_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_);
lean_dec(v_a_1474_);
lean_dec_ref(v_a_1473_);
lean_dec(v_a_1472_);
lean_dec_ref(v_a_1471_);
return v_res_1477_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go_spec__1(lean_object* v_msg_1478_){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = l_Lean_instInhabitedExpr;
v___x_1480_ = lean_panic_fn_borrowed(v___x_1479_, v_msg_1478_);
return v___x_1480_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3(void){
_start:
{
lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1484_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__2));
v___x_1485_ = lean_unsigned_to_nat(20u);
v___x_1486_ = lean_unsigned_to_nat(216u);
v___x_1487_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__1));
v___x_1488_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__0));
v___x_1489_ = l_mkPanicMessageWithDecl(v___x_1488_, v___x_1487_, v___x_1486_, v___x_1485_, v___x_1484_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(uint8_t v_pu_1490_, lean_object* v_s_1491_, uint8_t v_translator_1492_, lean_object* v_e_1493_){
_start:
{
uint8_t v___x_1494_; 
v___x_1494_ = l_Lean_Expr_hasFVar(v_e_1493_);
if (v___x_1494_ == 0)
{
return v_e_1493_;
}
else
{
switch(lean_ptr_tag(v_e_1493_))
{
case 1:
{
lean_object* v_fvarId_1495_; lean_object* v___x_1496_; 
v_fvarId_1495_ = lean_ctor_get(v_e_1493_, 0);
v___x_1496_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_s_1491_, v_fvarId_1495_);
if (!lean_is_scalar(v___x_1496_))
{
lean_object* v_val_1497_; 
lean_dec_ref_known(v_e_1493_, 1);
v_val_1497_ = lean_ctor_get(v___x_1496_, 0);
lean_inc(v_val_1497_);
lean_dec_ref_known(v___x_1496_, 1);
switch(lean_obj_tag(v_val_1497_))
{
case 0:
{
lean_object* v___x_1498_; 
v___x_1498_ = l_Lean_Compiler_LCNF_erasedExpr;
return v___x_1498_;
}
case 1:
{
if (v_translator_1492_ == 0)
{
lean_object* v_fvarId_1499_; lean_object* v___x_1500_; 
v_fvarId_1499_ = lean_ctor_get(v_val_1497_, 0);
lean_inc(v_fvarId_1499_);
lean_dec_ref_known(v_val_1497_, 1);
v___x_1500_ = l_Lean_Expr_fvar___override(v_fvarId_1499_);
v_e_1493_ = v___x_1500_;
goto _start;
}
else
{
lean_object* v_fvarId_1502_; lean_object* v___x_1503_; 
v_fvarId_1502_ = lean_ctor_get(v_val_1497_, 0);
lean_inc(v_fvarId_1502_);
lean_dec_ref_known(v_val_1497_, 1);
v___x_1503_ = l_Lean_Expr_fvar___override(v_fvarId_1502_);
return v___x_1503_;
}
}
case 2:
{
if (v_translator_1492_ == 0)
{
lean_object* v_expr_1504_; 
v_expr_1504_ = lean_ctor_get(v_val_1497_, 0);
lean_inc_ref(v_expr_1504_);
lean_dec_ref_known(v_val_1497_, 1);
v_e_1493_ = v_expr_1504_;
goto _start;
}
else
{
lean_object* v_expr_1506_; 
v_expr_1506_ = lean_ctor_get(v_val_1497_, 0);
lean_inc_ref(v_expr_1506_);
lean_dec_ref_known(v_val_1497_, 1);
return v_expr_1506_;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_e_1493_;
}
}
case 5:
{
lean_object* v_fn_1507_; lean_object* v_arg_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; size_t v___x_1511_; size_t v___x_1512_; uint8_t v___x_1513_; 
v_fn_1507_ = lean_ctor_get(v_e_1493_, 0);
v_arg_1508_ = lean_ctor_get(v_e_1493_, 1);
lean_inc_ref(v_fn_1507_);
v___x_1509_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(v_pu_1490_, v_s_1491_, v_translator_1492_, v_fn_1507_);
lean_inc_ref(v_arg_1508_);
v___x_1510_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1490_, v_s_1491_, v_translator_1492_, v_arg_1508_);
v___x_1511_ = lean_ptr_addr(v_fn_1507_);
v___x_1512_ = lean_ptr_addr(v___x_1509_);
v___x_1513_ = lean_usize_dec_eq(v___x_1511_, v___x_1512_);
if (v___x_1513_ == 0)
{
lean_object* v___x_1514_; lean_object* v___x_1515_; 
lean_dec_ref_known(v_e_1493_, 2);
v___x_1514_ = l_Lean_Expr_app___override(v___x_1509_, v___x_1510_);
v___x_1515_ = l_Lean_Expr_headBeta(v___x_1514_);
lean_dec_ref(v___x_1514_);
return v___x_1515_;
}
else
{
size_t v___x_1516_; size_t v___x_1517_; uint8_t v___x_1518_; 
v___x_1516_ = lean_ptr_addr(v_arg_1508_);
v___x_1517_ = lean_ptr_addr(v___x_1510_);
v___x_1518_ = lean_usize_dec_eq(v___x_1516_, v___x_1517_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; lean_object* v___x_1520_; 
lean_dec_ref_known(v_e_1493_, 2);
v___x_1519_ = l_Lean_Expr_app___override(v___x_1509_, v___x_1510_);
v___x_1520_ = l_Lean_Expr_headBeta(v___x_1519_);
lean_dec_ref(v___x_1519_);
return v___x_1520_;
}
else
{
lean_object* v___x_1521_; 
lean_dec_ref(v___x_1510_);
lean_dec_ref(v___x_1509_);
v___x_1521_ = l_Lean_Expr_headBeta(v_e_1493_);
lean_dec_ref_known(v_e_1493_, 2);
return v___x_1521_;
}
}
}
case 6:
{
lean_object* v_binderName_1522_; lean_object* v_binderType_1523_; lean_object* v_body_1524_; uint8_t v_binderInfo_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; size_t v___x_1528_; size_t v___x_1529_; uint8_t v___x_1530_; 
v_binderName_1522_ = lean_ctor_get(v_e_1493_, 0);
v_binderType_1523_ = lean_ctor_get(v_e_1493_, 1);
v_body_1524_ = lean_ctor_get(v_e_1493_, 2);
v_binderInfo_1525_ = lean_ctor_get_uint8(v_e_1493_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1523_);
v___x_1526_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1490_, v_s_1491_, v_translator_1492_, v_binderType_1523_);
lean_inc_ref(v_body_1524_);
v___x_1527_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1490_, v_s_1491_, v_translator_1492_, v_body_1524_);
v___x_1528_ = lean_ptr_addr(v_binderType_1523_);
v___x_1529_ = lean_ptr_addr(v___x_1526_);
v___x_1530_ = lean_usize_dec_eq(v___x_1528_, v___x_1529_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1531_; 
lean_inc(v_binderName_1522_);
lean_dec_ref_known(v_e_1493_, 3);
v___x_1531_ = l_Lean_Expr_lam___override(v_binderName_1522_, v___x_1526_, v___x_1527_, v_binderInfo_1525_);
return v___x_1531_;
}
else
{
size_t v___x_1532_; size_t v___x_1533_; uint8_t v___x_1534_; 
v___x_1532_ = lean_ptr_addr(v_body_1524_);
v___x_1533_ = lean_ptr_addr(v___x_1527_);
v___x_1534_ = lean_usize_dec_eq(v___x_1532_, v___x_1533_);
if (v___x_1534_ == 0)
{
lean_object* v___x_1535_; 
lean_inc(v_binderName_1522_);
lean_dec_ref_known(v_e_1493_, 3);
v___x_1535_ = l_Lean_Expr_lam___override(v_binderName_1522_, v___x_1526_, v___x_1527_, v_binderInfo_1525_);
return v___x_1535_;
}
else
{
uint8_t v___x_1536_; 
v___x_1536_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1525_, v_binderInfo_1525_);
if (v___x_1536_ == 0)
{
lean_object* v___x_1537_; 
lean_inc(v_binderName_1522_);
lean_dec_ref_known(v_e_1493_, 3);
v___x_1537_ = l_Lean_Expr_lam___override(v_binderName_1522_, v___x_1526_, v___x_1527_, v_binderInfo_1525_);
return v___x_1537_;
}
else
{
lean_dec_ref(v___x_1527_);
lean_dec_ref(v___x_1526_);
return v_e_1493_;
}
}
}
}
case 7:
{
lean_object* v_binderName_1538_; lean_object* v_binderType_1539_; lean_object* v_body_1540_; uint8_t v_binderInfo_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; size_t v___x_1544_; size_t v___x_1545_; uint8_t v___x_1546_; 
v_binderName_1538_ = lean_ctor_get(v_e_1493_, 0);
v_binderType_1539_ = lean_ctor_get(v_e_1493_, 1);
v_body_1540_ = lean_ctor_get(v_e_1493_, 2);
v_binderInfo_1541_ = lean_ctor_get_uint8(v_e_1493_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1539_);
v___x_1542_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1490_, v_s_1491_, v_translator_1492_, v_binderType_1539_);
lean_inc_ref(v_body_1540_);
v___x_1543_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1490_, v_s_1491_, v_translator_1492_, v_body_1540_);
v___x_1544_ = lean_ptr_addr(v_binderType_1539_);
v___x_1545_ = lean_ptr_addr(v___x_1542_);
v___x_1546_ = lean_usize_dec_eq(v___x_1544_, v___x_1545_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1547_; 
lean_inc(v_binderName_1538_);
lean_dec_ref_known(v_e_1493_, 3);
v___x_1547_ = l_Lean_Expr_forallE___override(v_binderName_1538_, v___x_1542_, v___x_1543_, v_binderInfo_1541_);
return v___x_1547_;
}
else
{
size_t v___x_1548_; size_t v___x_1549_; uint8_t v___x_1550_; 
v___x_1548_ = lean_ptr_addr(v_body_1540_);
v___x_1549_ = lean_ptr_addr(v___x_1543_);
v___x_1550_ = lean_usize_dec_eq(v___x_1548_, v___x_1549_);
if (v___x_1550_ == 0)
{
lean_object* v___x_1551_; 
lean_inc(v_binderName_1538_);
lean_dec_ref_known(v_e_1493_, 3);
v___x_1551_ = l_Lean_Expr_forallE___override(v_binderName_1538_, v___x_1542_, v___x_1543_, v_binderInfo_1541_);
return v___x_1551_;
}
else
{
uint8_t v___x_1552_; 
v___x_1552_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1541_, v_binderInfo_1541_);
if (v___x_1552_ == 0)
{
lean_object* v___x_1553_; 
lean_inc(v_binderName_1538_);
lean_dec_ref_known(v_e_1493_, 3);
v___x_1553_ = l_Lean_Expr_forallE___override(v_binderName_1538_, v___x_1542_, v___x_1543_, v_binderInfo_1541_);
return v___x_1553_;
}
else
{
lean_dec_ref(v___x_1543_);
lean_dec_ref(v___x_1542_);
return v_e_1493_;
}
}
}
}
case 8:
{
lean_object* v___x_1554_; lean_object* v___x_1555_; 
lean_dec_ref_known(v_e_1493_, 4);
v___x_1554_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3, &l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___closed__3);
v___x_1555_ = l_panic___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go_spec__1(v___x_1554_);
return v___x_1555_;
}
case 10:
{
lean_object* v_data_1556_; lean_object* v_expr_1557_; lean_object* v___x_1558_; size_t v___x_1559_; size_t v___x_1560_; uint8_t v___x_1561_; 
v_data_1556_ = lean_ctor_get(v_e_1493_, 0);
v_expr_1557_ = lean_ctor_get(v_e_1493_, 1);
lean_inc_ref(v_expr_1557_);
v___x_1558_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1490_, v_s_1491_, v_translator_1492_, v_expr_1557_);
v___x_1559_ = lean_ptr_addr(v_expr_1557_);
v___x_1560_ = lean_ptr_addr(v___x_1558_);
v___x_1561_ = lean_usize_dec_eq(v___x_1559_, v___x_1560_);
if (v___x_1561_ == 0)
{
lean_object* v___x_1562_; 
lean_inc(v_data_1556_);
lean_dec_ref_known(v_e_1493_, 2);
v___x_1562_ = l_Lean_Expr_mdata___override(v_data_1556_, v___x_1558_);
return v___x_1562_;
}
else
{
lean_dec_ref(v___x_1558_);
return v_e_1493_;
}
}
case 11:
{
lean_object* v_typeName_1563_; lean_object* v_idx_1564_; lean_object* v_struct_1565_; lean_object* v___x_1566_; size_t v___x_1567_; size_t v___x_1568_; uint8_t v___x_1569_; 
v_typeName_1563_ = lean_ctor_get(v_e_1493_, 0);
v_idx_1564_ = lean_ctor_get(v_e_1493_, 1);
v_struct_1565_ = lean_ctor_get(v_e_1493_, 2);
lean_inc_ref(v_struct_1565_);
v___x_1566_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1490_, v_s_1491_, v_translator_1492_, v_struct_1565_);
v___x_1567_ = lean_ptr_addr(v_struct_1565_);
v___x_1568_ = lean_ptr_addr(v___x_1566_);
v___x_1569_ = lean_usize_dec_eq(v___x_1567_, v___x_1568_);
if (v___x_1569_ == 0)
{
lean_object* v___x_1570_; 
lean_inc(v_idx_1564_);
lean_inc(v_typeName_1563_);
lean_dec_ref_known(v_e_1493_, 3);
v___x_1570_ = l_Lean_Expr_proj___override(v_typeName_1563_, v_idx_1564_, v___x_1566_);
return v___x_1570_;
}
else
{
lean_dec_ref(v___x_1566_);
return v_e_1493_;
}
}
default: 
{
return v_e_1493_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(uint8_t v_pu_1571_, lean_object* v_s_1572_, uint8_t v_translator_1573_, lean_object* v_e_1574_){
_start:
{
if (lean_ptr_tag(v_e_1574_) == 5)
{
lean_object* v_fn_1575_; lean_object* v_arg_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; size_t v___x_1579_; size_t v___x_1580_; uint8_t v___x_1581_; 
v_fn_1575_ = lean_ctor_get(v_e_1574_, 0);
v_arg_1576_ = lean_ctor_get(v_e_1574_, 1);
lean_inc_ref(v_fn_1575_);
v___x_1577_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(v_pu_1571_, v_s_1572_, v_translator_1573_, v_fn_1575_);
lean_inc_ref(v_arg_1576_);
v___x_1578_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1571_, v_s_1572_, v_translator_1573_, v_arg_1576_);
v___x_1579_ = lean_ptr_addr(v_fn_1575_);
v___x_1580_ = lean_ptr_addr(v___x_1577_);
v___x_1581_ = lean_usize_dec_eq(v___x_1579_, v___x_1580_);
if (v___x_1581_ == 0)
{
lean_object* v___x_1582_; 
lean_dec_ref_known(v_e_1574_, 2);
v___x_1582_ = l_Lean_Expr_app___override(v___x_1577_, v___x_1578_);
return v___x_1582_;
}
else
{
size_t v___x_1583_; size_t v___x_1584_; uint8_t v___x_1585_; 
v___x_1583_ = lean_ptr_addr(v_arg_1576_);
v___x_1584_ = lean_ptr_addr(v___x_1578_);
v___x_1585_ = lean_usize_dec_eq(v___x_1583_, v___x_1584_);
if (v___x_1585_ == 0)
{
lean_object* v___x_1586_; 
lean_dec_ref_known(v_e_1574_, 2);
v___x_1586_ = l_Lean_Expr_app___override(v___x_1577_, v___x_1578_);
return v___x_1586_;
}
else
{
lean_dec_ref(v___x_1578_);
lean_dec_ref(v___x_1577_);
return v_e_1574_;
}
}
}
else
{
lean_object* v___x_1587_; 
v___x_1587_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1571_, v_s_1572_, v_translator_1573_, v_e_1574_);
return v___x_1587_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp___boxed(lean_object* v_pu_1588_, lean_object* v_s_1589_, lean_object* v_translator_1590_, lean_object* v_e_1591_){
_start:
{
uint8_t v_pu_boxed_1592_; uint8_t v_translator_boxed_1593_; lean_object* v_res_1594_; 
v_pu_boxed_1592_ = lean_unbox(v_pu_1588_);
v_translator_boxed_1593_ = lean_unbox(v_translator_1590_);
v_res_1594_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_goApp(v_pu_boxed_1592_, v_s_1589_, v_translator_boxed_1593_, v_e_1591_);
lean_dec_ref(v_s_1589_);
return v_res_1594_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go___boxed(lean_object* v_pu_1595_, lean_object* v_s_1596_, lean_object* v_translator_1597_, lean_object* v_e_1598_){
_start:
{
uint8_t v_pu_boxed_1599_; uint8_t v_translator_boxed_1600_; lean_object* v_res_1601_; 
v_pu_boxed_1599_ = lean_unbox(v_pu_1595_);
v_translator_boxed_1600_ = lean_unbox(v_translator_1597_);
v_res_1601_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_boxed_1599_, v_s_1596_, v_translator_boxed_1600_, v_e_1598_);
lean_dec_ref(v_s_1596_);
return v_res_1601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp(uint8_t v_pu_1602_, lean_object* v_s_1603_, lean_object* v_e_1604_, uint8_t v_translator_1605_){
_start:
{
lean_object* v___x_1606_; 
v___x_1606_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1602_, v_s_1603_, v_translator_1605_, v_e_1604_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp___boxed(lean_object* v_pu_1607_, lean_object* v_s_1608_, lean_object* v_e_1609_, lean_object* v_translator_1610_){
_start:
{
uint8_t v_pu_boxed_1611_; uint8_t v_translator_boxed_1612_; lean_object* v_res_1613_; 
v_pu_boxed_1611_ = lean_unbox(v_pu_1607_);
v_translator_boxed_1612_ = lean_unbox(v_translator_1610_);
v_res_1613_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp(v_pu_boxed_1611_, v_s_1608_, v_e_1609_, v_translator_boxed_1612_);
lean_dec_ref(v_s_1608_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl(lean_object* v_x_1614_){
_start:
{
lean_object* v___x_1615_; 
v___x_1615_ = lean_obj_tag_nat(v_x_1614_);
return v___x_1615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl___boxed(lean_object* v_x_1616_){
_start:
{
lean_object* v_res_1617_; 
v_res_1617_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorIdx___impl(v_x_1616_);
lean_dec(v_x_1616_);
return v_res_1617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(lean_object* v_t_1618_, lean_object* v_k_1619_){
_start:
{
if (!lean_is_scalar(v_t_1618_))
{
lean_object* v_fvarId_1620_; lean_object* v___x_1621_; 
v_fvarId_1620_ = lean_ctor_get(v_t_1618_, 0);
lean_inc(v_fvarId_1620_);
lean_dec_ref_known(v_t_1618_, 1);
v___x_1621_ = lean_apply_1(v_k_1619_, v_fvarId_1620_);
return v___x_1621_;
}
else
{
return v_k_1619_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim(lean_object* v_motive_1622_, lean_object* v_ctorIdx_1623_, lean_object* v_t_1624_, lean_object* v_h_1625_, lean_object* v_k_1626_){
_start:
{
lean_object* v___x_1627_; 
v___x_1627_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1624_, v_k_1626_);
return v___x_1627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___boxed(lean_object* v_motive_1628_, lean_object* v_ctorIdx_1629_, lean_object* v_t_1630_, lean_object* v_h_1631_, lean_object* v_k_1632_){
_start:
{
lean_object* v_res_1633_; 
v_res_1633_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim(v_motive_1628_, v_ctorIdx_1629_, v_t_1630_, v_h_1631_, v_k_1632_);
lean_dec(v_ctorIdx_1629_);
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_fvar_elim___redArg(lean_object* v_t_1634_, lean_object* v_fvar_1635_){
_start:
{
lean_object* v___x_1636_; 
v___x_1636_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1634_, v_fvar_1635_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_fvar_elim(lean_object* v_motive_1637_, lean_object* v_t_1638_, lean_object* v_h_1639_, lean_object* v_fvar_1640_){
_start:
{
lean_object* v___x_1641_; 
v___x_1641_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1638_, v_fvar_1640_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_erased_elim___redArg(lean_object* v_t_1642_, lean_object* v_erased_1643_){
_start:
{
lean_object* v___x_1644_; 
v___x_1644_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1642_, v_erased_1643_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_NormFVarResult_erased_elim(lean_object* v_motive_1645_, lean_object* v_t_1646_, lean_object* v_h_1647_, lean_object* v_erased_1648_){
_start:
{
lean_object* v___x_1649_; 
v___x_1649_ = l_Lean_Compiler_LCNF_NormFVarResult_ctorElim___redArg(v_t_1646_, v_erased_1648_);
return v___x_1649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg(lean_object* v_s_1654_, lean_object* v_fvarId_1655_, uint8_t v_translator_1656_){
_start:
{
lean_object* v___x_1657_; 
v___x_1657_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_s_1654_, v_fvarId_1655_);
if (!lean_is_scalar(v___x_1657_))
{
lean_object* v_val_1659_; 
lean_dec(v_fvarId_1655_);
v_val_1659_ = lean_ctor_get(v___x_1657_, 0);
lean_inc(v_val_1659_);
lean_dec_ref_known(v___x_1657_, 1);
if (lean_obj_tag(v_val_1659_) == 1)
{
if (v_translator_1656_ == 0)
{
lean_object* v_fvarId_1660_; 
v_fvarId_1660_ = lean_ctor_get(v_val_1659_, 0);
lean_inc(v_fvarId_1660_);
lean_dec_ref_known(v_val_1659_, 1);
v_fvarId_1655_ = v_fvarId_1660_;
goto _start;
}
else
{
lean_object* v_fvarId_1662_; lean_object* v___x_1664_; uint8_t v_isShared_1665_; uint8_t v_isSharedCheck_1669_; 
v_fvarId_1662_ = lean_ctor_get(v_val_1659_, 0);
v_isSharedCheck_1669_ = !lean_is_exclusive(v_val_1659_);
if (v_isSharedCheck_1669_ == 0)
{
v___x_1664_ = v_val_1659_;
v_isShared_1665_ = v_isSharedCheck_1669_;
goto v_resetjp_1663_;
}
else
{
lean_inc(v_fvarId_1662_);
lean_dec(v_val_1659_);
v___x_1664_ = lean_box(0);
v_isShared_1665_ = v_isSharedCheck_1669_;
goto v_resetjp_1663_;
}
v_resetjp_1663_:
{
lean_object* v___x_1667_; 
if (v_isShared_1665_ == 0)
{
lean_ctor_set_tag(v___x_1664_, 0);
v___x_1667_ = v___x_1664_;
goto v_reusejp_1666_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v_fvarId_1662_);
v___x_1667_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1666_;
}
v_reusejp_1666_:
{
return v___x_1667_;
}
}
}
}
else
{
lean_object* v___x_1670_; 
lean_dec(v_val_1659_);
v___x_1670_ = lean_box(1);
return v___x_1670_;
}
}
else
{
lean_object* v___x_1658_; 
v___x_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1658_, 0, v_fvarId_1655_);
return v___x_1658_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___redArg___boxed(lean_object* v_s_1671_, lean_object* v_fvarId_1672_, lean_object* v_translator_1673_){
_start:
{
uint8_t v_translator_boxed_1674_; lean_object* v_res_1675_; 
v_translator_boxed_1674_ = lean_unbox(v_translator_1673_);
v_res_1675_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1671_, v_fvarId_1672_, v_translator_boxed_1674_);
lean_dec_ref(v_s_1671_);
return v_res_1675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp(uint8_t v_pu_1676_, lean_object* v_s_1677_, lean_object* v_fvarId_1678_, uint8_t v_translator_1679_){
_start:
{
lean_object* v___x_1680_; 
v___x_1680_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1677_, v_fvarId_1678_, v_translator_1679_);
return v___x_1680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVarImp___boxed(lean_object* v_pu_1681_, lean_object* v_s_1682_, lean_object* v_fvarId_1683_, lean_object* v_translator_1684_){
_start:
{
uint8_t v_pu_boxed_1685_; uint8_t v_translator_boxed_1686_; lean_object* v_res_1687_; 
v_pu_boxed_1685_ = lean_unbox(v_pu_1681_);
v_translator_boxed_1686_ = lean_unbox(v_translator_1684_);
v_res_1687_ = l_Lean_Compiler_LCNF_normFVarImp(v_pu_boxed_1685_, v_s_1682_, v_fvarId_1683_, v_translator_boxed_1686_);
lean_dec_ref(v_s_1682_);
return v_res_1687_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(uint8_t v_pu_1688_, lean_object* v_s_1689_, lean_object* v_arg_1690_, uint8_t v_translator_1691_){
_start:
{
switch(lean_obj_tag(v_arg_1690_))
{
case 0:
{
return v_arg_1690_;
}
case 1:
{
lean_object* v_fvarId_1692_; lean_object* v___x_1693_; 
v_fvarId_1692_ = lean_ctor_get(v_arg_1690_, 0);
v___x_1693_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_getType_spec__0___redArg(v_s_1689_, v_fvarId_1692_);
if (!lean_is_scalar(v___x_1693_))
{
lean_object* v_val_1694_; 
lean_dec_ref_known(v_arg_1690_, 1);
v_val_1694_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_val_1694_);
lean_dec_ref_known(v___x_1693_, 1);
switch(lean_obj_tag(v_val_1694_))
{
case 0:
{
lean_object* v___x_1695_; 
v___x_1695_ = lean_box(0);
return v___x_1695_;
}
case 1:
{
lean_object* v_fvarId_1696_; lean_object* v___x_1698_; uint8_t v_isShared_1699_; uint8_t v_isSharedCheck_1704_; 
v_fvarId_1696_ = lean_ctor_get(v_val_1694_, 0);
v_isSharedCheck_1704_ = !lean_is_exclusive(v_val_1694_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1698_ = v_val_1694_;
v_isShared_1699_ = v_isSharedCheck_1704_;
goto v_resetjp_1697_;
}
else
{
lean_inc(v_fvarId_1696_);
lean_dec(v_val_1694_);
v___x_1698_ = lean_box(0);
v_isShared_1699_ = v_isSharedCheck_1704_;
goto v_resetjp_1697_;
}
v_resetjp_1697_:
{
lean_object* v___x_1701_; 
if (v_isShared_1699_ == 0)
{
v___x_1701_ = v___x_1698_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1703_; 
v_reuseFailAlloc_1703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1703_, 0, v_fvarId_1696_);
v___x_1701_ = v_reuseFailAlloc_1703_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
if (v_translator_1691_ == 0)
{
v_arg_1690_ = v___x_1701_;
goto _start;
}
else
{
return v___x_1701_;
}
}
}
}
case 2:
{
lean_object* v_expr_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1712_; 
v_expr_1705_ = lean_ctor_get(v_val_1694_, 0);
v_isSharedCheck_1712_ = !lean_is_exclusive(v_val_1694_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1707_ = v_val_1694_;
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_expr_1705_);
lean_dec(v_val_1694_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1712_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1710_; 
if (v_isShared_1708_ == 0)
{
v___x_1710_ = v___x_1707_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_expr_1705_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
return v___x_1710_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_arg_1690_;
}
}
case 2:
{
lean_object* v_expr_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v_expr_1713_ = lean_ctor_get(v_arg_1690_, 0);
lean_inc_ref(v_expr_1713_);
v___x_1714_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1688_, v_s_1689_, v_translator_1691_, v_expr_1713_);
v___x_1715_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_Arg_updateTypeImp(v_pu_1688_, v_arg_1690_, v___x_1714_);
return v___x_1715_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp___boxed(lean_object* v_pu_1716_, lean_object* v_s_1717_, lean_object* v_arg_1718_, lean_object* v_translator_1719_){
_start:
{
uint8_t v_pu_boxed_1720_; uint8_t v_translator_boxed_1721_; lean_object* v_res_1722_; 
v_pu_boxed_1720_ = lean_unbox(v_pu_1716_);
v_translator_boxed_1721_ = lean_unbox(v_translator_1719_);
v_res_1722_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_boxed_1720_, v_s_1717_, v_arg_1718_, v_translator_boxed_1721_);
lean_dec_ref(v_s_1717_);
return v_res_1722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(uint8_t v_pu_1723_, lean_object* v_s_1724_, uint8_t v_translator_1725_, lean_object* v_i_1726_, lean_object* v_as_1727_){
_start:
{
lean_object* v___x_1728_; uint8_t v___x_1729_; 
v___x_1728_ = lean_array_get_size(v_as_1727_);
v___x_1729_ = lean_nat_dec_lt(v_i_1726_, v___x_1728_);
if (v___x_1729_ == 0)
{
lean_dec(v_i_1726_);
return v_as_1727_;
}
else
{
lean_object* v_a_1730_; lean_object* v___x_1731_; size_t v___x_1732_; size_t v___x_1733_; uint8_t v___x_1734_; 
v_a_1730_ = lean_array_fget_borrowed(v_as_1727_, v_i_1726_);
lean_inc(v_a_1730_);
v___x_1731_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_1723_, v_s_1724_, v_a_1730_, v_translator_1725_);
v___x_1732_ = lean_ptr_addr(v_a_1730_);
v___x_1733_ = lean_ptr_addr(v___x_1731_);
v___x_1734_ = lean_usize_dec_eq(v___x_1732_, v___x_1733_);
if (v___x_1734_ == 0)
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1735_ = lean_unsigned_to_nat(1u);
v___x_1736_ = lean_nat_add(v_i_1726_, v___x_1735_);
v___x_1737_ = lean_array_fset(v_as_1727_, v_i_1726_, v___x_1731_);
lean_dec(v_i_1726_);
v_i_1726_ = v___x_1736_;
v_as_1727_ = v___x_1737_;
goto _start;
}
else
{
lean_object* v___x_1739_; lean_object* v___x_1740_; 
lean_dec(v___x_1731_);
v___x_1739_ = lean_unsigned_to_nat(1u);
v___x_1740_ = lean_nat_add(v_i_1726_, v___x_1739_);
lean_dec(v_i_1726_);
v_i_1726_ = v___x_1740_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0___boxed(lean_object* v_pu_1742_, lean_object* v_s_1743_, lean_object* v_translator_1744_, lean_object* v_i_1745_, lean_object* v_as_1746_){
_start:
{
uint8_t v_pu_boxed_1747_; uint8_t v_translator_boxed_1748_; lean_object* v_res_1749_; 
v_pu_boxed_1747_ = lean_unbox(v_pu_1742_);
v_translator_boxed_1748_ = lean_unbox(v_translator_1744_);
v_res_1749_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(v_pu_boxed_1747_, v_s_1743_, v_translator_boxed_1748_, v_i_1745_, v_as_1746_);
lean_dec_ref(v_s_1743_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(uint8_t v_pu_1750_, lean_object* v_s_1751_, lean_object* v_args_1752_, uint8_t v_translator_1753_){
_start:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1754_ = lean_unsigned_to_nat(0u);
v___x_1755_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp_spec__0(v_pu_1750_, v_s_1751_, v_translator_1753_, v___x_1754_, v_args_1752_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp___boxed(lean_object* v_pu_1756_, lean_object* v_s_1757_, lean_object* v_args_1758_, lean_object* v_translator_1759_){
_start:
{
uint8_t v_pu_boxed_1760_; uint8_t v_translator_boxed_1761_; lean_object* v_res_1762_; 
v_pu_boxed_1760_ = lean_unbox(v_pu_1756_);
v_translator_boxed_1761_ = lean_unbox(v_translator_1759_);
v_res_1762_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_boxed_1760_, v_s_1757_, v_args_1758_, v_translator_boxed_1761_);
lean_dec_ref(v_s_1757_);
return v_res_1762_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(uint8_t v_pu_1763_, lean_object* v_s_1764_, lean_object* v_e_1765_, uint8_t v_translator_1766_){
_start:
{
lean_object* v_fvarId_1768_; lean_object* v_args_1774_; 
switch(lean_obj_tag(v_e_1765_))
{
case 2:
{
lean_object* v_struct_1777_; lean_object* v___x_1778_; 
v_struct_1777_ = lean_ctor_get(v_e_1765_, 2);
lean_inc(v_struct_1777_);
v___x_1778_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1764_, v_struct_1777_, v_translator_1766_);
if (!lean_is_scalar(v___x_1778_))
{
lean_object* v_fvarId_1779_; lean_object* v___x_1780_; 
v_fvarId_1779_ = lean_ctor_get(v___x_1778_, 0);
lean_inc(v_fvarId_1779_);
lean_dec_ref_known(v___x_1778_, 1);
v___x_1780_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1763_, v_e_1765_, v_fvarId_1779_);
return v___x_1780_;
}
else
{
lean_object* v___x_1781_; 
lean_dec_ref_known(v_e_1765_, 3);
v___x_1781_ = lean_box(1);
return v___x_1781_;
}
}
case 3:
{
lean_object* v_args_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
v_args_1782_ = lean_ctor_get(v_e_1765_, 2);
lean_inc_ref(v_args_1782_);
v___x_1783_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1763_, v_s_1764_, v_args_1782_, v_translator_1766_);
v___x_1784_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1765_, v___x_1783_);
return v___x_1784_;
}
case 4:
{
lean_object* v_fvarId_1785_; lean_object* v_args_1786_; lean_object* v___x_1787_; 
v_fvarId_1785_ = lean_ctor_get(v_e_1765_, 0);
v_args_1786_ = lean_ctor_get(v_e_1765_, 1);
lean_inc(v_fvarId_1785_);
v___x_1787_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1764_, v_fvarId_1785_, v_translator_1766_);
if (!lean_is_scalar(v___x_1787_))
{
lean_object* v_fvarId_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; 
v_fvarId_1788_ = lean_ctor_get(v___x_1787_, 0);
lean_inc(v_fvarId_1788_);
lean_dec_ref_known(v___x_1787_, 1);
lean_inc_ref(v_args_1786_);
v___x_1789_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1763_, v_s_1764_, v_args_1786_, v_translator_1766_);
v___x_1790_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateFVarImp___redArg(v_e_1765_, v_fvarId_1788_, v___x_1789_);
return v___x_1790_;
}
else
{
lean_object* v___x_1791_; 
lean_dec_ref_known(v_e_1765_, 2);
v___x_1791_ = lean_box(1);
return v___x_1791_;
}
}
case 5:
{
lean_object* v_args_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; 
v_args_1792_ = lean_ctor_get(v_e_1765_, 1);
lean_inc_ref(v_args_1792_);
v___x_1793_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1763_, v_s_1764_, v_args_1792_, v_translator_1766_);
v___x_1794_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1765_, v___x_1793_);
return v___x_1794_;
}
case 6:
{
lean_object* v_var_1795_; 
v_var_1795_ = lean_ctor_get(v_e_1765_, 1);
lean_inc(v_var_1795_);
v_fvarId_1768_ = v_var_1795_;
goto v___jp_1767_;
}
case 7:
{
lean_object* v_var_1796_; 
v_var_1796_ = lean_ctor_get(v_e_1765_, 1);
lean_inc(v_var_1796_);
v_fvarId_1768_ = v_var_1796_;
goto v___jp_1767_;
}
case 8:
{
lean_object* v_var_1797_; lean_object* v___x_1798_; 
v_var_1797_ = lean_ctor_get(v_e_1765_, 2);
lean_inc(v_var_1797_);
v___x_1798_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1764_, v_var_1797_, v_translator_1766_);
if (!lean_is_scalar(v___x_1798_))
{
lean_object* v_fvarId_1799_; lean_object* v___x_1800_; 
v_fvarId_1799_ = lean_ctor_get(v___x_1798_, 0);
lean_inc(v_fvarId_1799_);
lean_dec_ref_known(v___x_1798_, 1);
v___x_1800_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1763_, v_e_1765_, v_fvarId_1799_);
return v___x_1800_;
}
else
{
lean_object* v___x_1801_; 
lean_dec_ref_known(v_e_1765_, 3);
v___x_1801_ = lean_box(1);
return v___x_1801_;
}
}
case 9:
{
lean_object* v_args_1802_; 
v_args_1802_ = lean_ctor_get(v_e_1765_, 1);
lean_inc_ref(v_args_1802_);
v_args_1774_ = v_args_1802_;
goto v___jp_1773_;
}
case 10:
{
lean_object* v_args_1803_; 
v_args_1803_ = lean_ctor_get(v_e_1765_, 1);
lean_inc_ref(v_args_1803_);
v_args_1774_ = v_args_1803_;
goto v___jp_1773_;
}
case 11:
{
lean_object* v_n_1804_; lean_object* v_var_1805_; lean_object* v___x_1806_; 
v_n_1804_ = lean_ctor_get(v_e_1765_, 0);
lean_inc(v_n_1804_);
v_var_1805_ = lean_ctor_get(v_e_1765_, 1);
lean_inc(v_var_1805_);
v___x_1806_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1764_, v_var_1805_, v_translator_1766_);
if (!lean_is_scalar(v___x_1806_))
{
lean_object* v_fvarId_1807_; lean_object* v___x_1808_; 
v_fvarId_1807_ = lean_ctor_get(v___x_1806_, 0);
lean_inc(v_fvarId_1807_);
lean_dec_ref_known(v___x_1806_, 1);
v___x_1808_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateResetImp___redArg(v_e_1765_, v_n_1804_, v_fvarId_1807_);
return v___x_1808_;
}
else
{
lean_object* v___x_1809_; 
lean_dec_ref_known(v_e_1765_, 2);
lean_dec(v_n_1804_);
v___x_1809_ = lean_box(1);
return v___x_1809_;
}
}
case 12:
{
lean_object* v_var_1810_; lean_object* v_i_1811_; uint8_t v_updateHeader_1812_; lean_object* v_args_1813_; lean_object* v___x_1814_; 
v_var_1810_ = lean_ctor_get(v_e_1765_, 0);
v_i_1811_ = lean_ctor_get(v_e_1765_, 1);
lean_inc_ref(v_i_1811_);
v_updateHeader_1812_ = lean_ctor_get_uint8(v_e_1765_, sizeof(void*)*3);
v_args_1813_ = lean_ctor_get(v_e_1765_, 2);
lean_inc(v_var_1810_);
v___x_1814_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1764_, v_var_1810_, v_translator_1766_);
if (!lean_is_scalar(v___x_1814_))
{
lean_object* v_fvarId_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; 
v_fvarId_1815_ = lean_ctor_get(v___x_1814_, 0);
lean_inc(v_fvarId_1815_);
lean_dec_ref_known(v___x_1814_, 1);
lean_inc_ref(v_args_1813_);
v___x_1816_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1763_, v_s_1764_, v_args_1813_, v_translator_1766_);
v___x_1817_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateReuseImp___redArg(v_e_1765_, v_fvarId_1815_, v_i_1811_, v_updateHeader_1812_, v___x_1816_);
return v___x_1817_;
}
else
{
lean_object* v___x_1818_; 
lean_dec_ref(v_i_1811_);
lean_dec_ref_known(v_e_1765_, 3);
v___x_1818_ = lean_box(1);
return v___x_1818_;
}
}
case 13:
{
lean_object* v_ty_1819_; lean_object* v_fvarId_1820_; lean_object* v___x_1821_; 
v_ty_1819_ = lean_ctor_get(v_e_1765_, 0);
lean_inc_ref(v_ty_1819_);
v_fvarId_1820_ = lean_ctor_get(v_e_1765_, 1);
lean_inc(v_fvarId_1820_);
v___x_1821_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1764_, v_fvarId_1820_, v_translator_1766_);
if (!lean_is_scalar(v___x_1821_))
{
lean_object* v_fvarId_1822_; lean_object* v___x_1823_; 
v_fvarId_1822_ = lean_ctor_get(v___x_1821_, 0);
lean_inc(v_fvarId_1822_);
lean_dec_ref_known(v___x_1821_, 1);
v___x_1823_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateBoxImp___redArg(v_e_1765_, v_ty_1819_, v_fvarId_1822_);
return v___x_1823_;
}
else
{
lean_object* v___x_1824_; 
lean_dec_ref(v_ty_1819_);
lean_dec_ref_known(v_e_1765_, 2);
v___x_1824_ = lean_box(1);
return v___x_1824_;
}
}
case 14:
{
lean_object* v_fvarId_1825_; lean_object* v___x_1826_; 
v_fvarId_1825_ = lean_ctor_get(v_e_1765_, 0);
lean_inc(v_fvarId_1825_);
v___x_1826_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1764_, v_fvarId_1825_, v_translator_1766_);
if (!lean_is_scalar(v___x_1826_))
{
lean_object* v_fvarId_1827_; lean_object* v___x_1828_; 
v_fvarId_1827_ = lean_ctor_get(v___x_1826_, 0);
lean_inc(v_fvarId_1827_);
lean_dec_ref_known(v___x_1826_, 1);
v___x_1828_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateUnboxImp___redArg(v_e_1765_, v_fvarId_1827_);
return v___x_1828_;
}
else
{
lean_object* v___x_1829_; 
lean_dec_ref_known(v_e_1765_, 1);
v___x_1829_ = lean_box(1);
return v___x_1829_;
}
}
case 15:
{
lean_object* v_fvarId_1830_; lean_object* v___x_1831_; 
v_fvarId_1830_ = lean_ctor_get(v_e_1765_, 0);
lean_inc(v_fvarId_1830_);
v___x_1831_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1764_, v_fvarId_1830_, v_translator_1766_);
if (!lean_is_scalar(v___x_1831_))
{
lean_object* v_fvarId_1832_; lean_object* v___x_1833_; 
v_fvarId_1832_ = lean_ctor_get(v___x_1831_, 0);
lean_inc(v_fvarId_1832_);
lean_dec_ref_known(v___x_1831_, 1);
v___x_1833_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateIsSharedImp___redArg(v_e_1765_, v_fvarId_1832_);
return v___x_1833_;
}
else
{
lean_object* v___x_1834_; 
lean_dec_ref_known(v_e_1765_, 1);
v___x_1834_ = lean_box(1);
return v___x_1834_;
}
}
default: 
{
return v_e_1765_;
}
}
v___jp_1767_:
{
lean_object* v___x_1769_; 
v___x_1769_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_s_1764_, v_fvarId_1768_, v_translator_1766_);
if (!lean_is_scalar(v___x_1769_))
{
lean_object* v_fvarId_1770_; lean_object* v___x_1771_; 
v_fvarId_1770_ = lean_ctor_get(v___x_1769_, 0);
lean_inc(v_fvarId_1770_);
lean_dec_ref_known(v___x_1769_, 1);
v___x_1771_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateProjImp(v_pu_1763_, v_e_1765_, v_fvarId_1770_);
return v___x_1771_;
}
else
{
lean_object* v___x_1772_; 
lean_dec(v_e_1765_);
v___x_1772_ = lean_box(1);
return v___x_1772_;
}
}
v___jp_1773_:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1775_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_1763_, v_s_1764_, v_args_1774_, v_translator_1766_);
v___x_1776_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_LetValue_updateArgsImp___redArg(v_e_1765_, v___x_1775_);
return v___x_1776_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp___boxed(lean_object* v_pu_1835_, lean_object* v_s_1836_, lean_object* v_e_1837_, lean_object* v_translator_1838_){
_start:
{
uint8_t v_pu_boxed_1839_; uint8_t v_translator_boxed_1840_; lean_object* v_res_1841_; 
v_pu_boxed_1839_ = lean_unbox(v_pu_1835_);
v_translator_boxed_1840_ = lean_unbox(v_translator_1838_);
v_res_1841_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_boxed_1839_, v_s_1836_, v_e_1837_, v_translator_boxed_1840_);
lean_dec_ref(v_s_1836_);
return v_res_1841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift___redArg(lean_object* v_inst_1842_, lean_object* v_inst_1843_){
_start:
{
lean_object* v___x_1844_; 
v___x_1844_ = lean_apply_2(v_inst_1842_, lean_box(0), v_inst_1843_);
return v___x_1844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift(uint8_t v_pu_1845_, uint8_t v_t_1846_, lean_object* v_m_1847_, lean_object* v_n_1848_, lean_object* v_inst_1849_, lean_object* v_inst_1850_){
_start:
{
lean_object* v___x_1851_; 
v___x_1851_ = lean_apply_2(v_inst_1849_, lean_box(0), v_inst_1850_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift___boxed(lean_object* v_pu_1852_, lean_object* v_t_1853_, lean_object* v_m_1854_, lean_object* v_n_1855_, lean_object* v_inst_1856_, lean_object* v_inst_1857_){
_start:
{
uint8_t v_pu_boxed_1858_; uint8_t v_t_boxed_1859_; lean_object* v_res_1860_; 
v_pu_boxed_1858_ = lean_unbox(v_pu_1852_);
v_t_boxed_1859_ = lean_unbox(v_t_1853_);
v_res_1860_ = l_Lean_Compiler_LCNF_instMonadFVarSubstOfMonadLift(v_pu_boxed_1858_, v_t_boxed_1859_, v_m_1854_, v_n_1855_, v_inst_1856_, v_inst_1857_);
return v_res_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0(lean_object* v_inst_1861_, lean_object* v_inst_1862_, lean_object* v_f_1863_){
_start:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; 
v___x_1864_ = lean_apply_1(v_inst_1861_, v_f_1863_);
v___x_1865_ = lean_apply_2(v_inst_1862_, lean_box(0), v___x_1864_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg(lean_object* v_inst_1866_, lean_object* v_inst_1867_){
_start:
{
lean_object* v___f_1868_; 
v___f_1868_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1868_, 0, v_inst_1867_);
lean_closure_set(v___f_1868_, 1, v_inst_1866_);
return v___f_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift(uint8_t v_pu_1869_, lean_object* v_m_1870_, lean_object* v_n_1871_, lean_object* v_inst_1872_, lean_object* v_inst_1873_){
_start:
{
lean_object* v___f_1874_; 
v___f_1874_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1874_, 0, v_inst_1873_);
lean_closure_set(v___f_1874_, 1, v_inst_1872_);
return v___f_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift___boxed(lean_object* v_pu_1875_, lean_object* v_m_1876_, lean_object* v_n_1877_, lean_object* v_inst_1878_, lean_object* v_inst_1879_){
_start:
{
uint8_t v_pu_boxed_1880_; lean_object* v_res_1881_; 
v_pu_boxed_1880_ = lean_unbox(v_pu_1875_);
v_res_1881_ = l_Lean_Compiler_LCNF_instMonadFVarSubstStateOfMonadLift(v_pu_boxed_1880_, v_m_1876_, v_n_1877_, v_inst_1878_, v_inst_1879_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___redArg___lam__0(lean_object* v___x_1882_, lean_object* v___x_1883_, lean_object* v_fvarId_1884_, lean_object* v_arg_1885_, lean_object* v_s_1886_){
_start:
{
lean_object* v___x_1887_; 
v___x_1887_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_1882_, v___x_1883_, v_s_1886_, v_fvarId_1884_, v_arg_1885_);
return v___x_1887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___redArg(lean_object* v_inst_1890_, lean_object* v_fvarId_1891_, lean_object* v_arg_1892_){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___f_1895_; lean_object* v___x_1896_; 
v___x_1893_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1894_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1895_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1895_, 0, v___x_1893_);
lean_closure_set(v___f_1895_, 1, v___x_1894_);
lean_closure_set(v___f_1895_, 2, v_fvarId_1891_);
lean_closure_set(v___f_1895_, 3, v_arg_1892_);
v___x_1896_ = lean_apply_1(v_inst_1890_, v___f_1895_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst(lean_object* v_m_1897_, uint8_t v_pu_1898_, lean_object* v_inst_1899_, lean_object* v_fvarId_1900_, lean_object* v_arg_1901_){
_start:
{
lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___f_1904_; lean_object* v___x_1905_; 
v___x_1902_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1903_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1904_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1904_, 0, v___x_1902_);
lean_closure_set(v___f_1904_, 1, v___x_1903_);
lean_closure_set(v___f_1904_, 2, v_fvarId_1900_);
lean_closure_set(v___f_1904_, 3, v_arg_1901_);
v___x_1905_ = lean_apply_1(v_inst_1899_, v___f_1904_);
return v___x_1905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addSubst___boxed(lean_object* v_m_1906_, lean_object* v_pu_1907_, lean_object* v_inst_1908_, lean_object* v_fvarId_1909_, lean_object* v_arg_1910_){
_start:
{
uint8_t v_pu_boxed_1911_; lean_object* v_res_1912_; 
v_pu_boxed_1911_ = lean_unbox(v_pu_1907_);
v_res_1912_ = l_Lean_Compiler_LCNF_addSubst(v_m_1906_, v_pu_boxed_1911_, v_inst_1908_, v_fvarId_1909_, v_arg_1910_);
return v_res_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0(lean_object* v_fvarId_x27_1913_, lean_object* v___x_1914_, lean_object* v___x_1915_, lean_object* v_fvarId_1916_, lean_object* v_s_1917_){
_start:
{
lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1918_, 0, v_fvarId_x27_1913_);
v___x_1919_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_1914_, v___x_1915_, v_s_1917_, v_fvarId_1916_, v___x_1918_);
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___redArg(lean_object* v_inst_1920_, lean_object* v_fvarId_1921_, lean_object* v_fvarId_x27_1922_){
_start:
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___f_1925_; lean_object* v___x_1926_; 
v___x_1923_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1924_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1925_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1925_, 0, v_fvarId_x27_1922_);
lean_closure_set(v___f_1925_, 1, v___x_1923_);
lean_closure_set(v___f_1925_, 2, v___x_1924_);
lean_closure_set(v___f_1925_, 3, v_fvarId_1921_);
v___x_1926_ = lean_apply_1(v_inst_1920_, v___f_1925_);
return v___x_1926_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst(lean_object* v_m_1927_, uint8_t v_ph_1928_, lean_object* v_inst_1929_, lean_object* v_fvarId_1930_, lean_object* v_fvarId_x27_1931_){
_start:
{
lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___f_1934_; lean_object* v___x_1935_; 
v___x_1932_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__0));
v___x_1933_ = ((lean_object*)(l_Lean_Compiler_LCNF_addSubst___redArg___closed__1));
v___f_1934_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_addFVarSubst___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1934_, 0, v_fvarId_x27_1931_);
lean_closure_set(v___f_1934_, 1, v___x_1932_);
lean_closure_set(v___f_1934_, 2, v___x_1933_);
lean_closure_set(v___f_1934_, 3, v_fvarId_1930_);
v___x_1935_ = lean_apply_1(v_inst_1929_, v___f_1934_);
return v___x_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_addFVarSubst___boxed(lean_object* v_m_1936_, lean_object* v_ph_1937_, lean_object* v_inst_1938_, lean_object* v_fvarId_1939_, lean_object* v_fvarId_x27_1940_){
_start:
{
uint8_t v_ph_boxed_1941_; lean_object* v_res_1942_; 
v_ph_boxed_1941_ = lean_unbox(v_ph_1937_);
v_res_1942_ = l_Lean_Compiler_LCNF_addFVarSubst(v_m_1936_, v_ph_boxed_1941_, v_inst_1938_, v_fvarId_1939_, v_fvarId_x27_1940_);
return v_res_1942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___lam__0(lean_object* v_fvarId_1943_, uint8_t v_t_1944_, lean_object* v_toPure_1945_, lean_object* v_____do__lift_1946_){
_start:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; 
v___x_1947_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_____do__lift_1946_, v_fvarId_1943_, v_t_1944_);
v___x_1948_ = lean_apply_2(v_toPure_1945_, lean_box(0), v___x_1947_);
return v___x_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed(lean_object* v_fvarId_1949_, lean_object* v_t_1950_, lean_object* v_toPure_1951_, lean_object* v_____do__lift_1952_){
_start:
{
uint8_t v_t_boxed_1953_; lean_object* v_res_1954_; 
v_t_boxed_1953_ = lean_unbox(v_t_1950_);
v_res_1954_ = l_Lean_Compiler_LCNF_normFVar___redArg___lam__0(v_fvarId_1949_, v_t_boxed_1953_, v_toPure_1951_, v_____do__lift_1952_);
lean_dec_ref(v_____do__lift_1952_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg(uint8_t v_t_1955_, lean_object* v_inst_1956_, lean_object* v_inst_1957_, lean_object* v_fvarId_1958_){
_start:
{
lean_object* v_toApplicative_1959_; lean_object* v_toBind_1960_; lean_object* v_toPure_1961_; lean_object* v___x_1962_; lean_object* v___f_1963_; lean_object* v___x_1964_; 
v_toApplicative_1959_ = lean_ctor_get(v_inst_1957_, 0);
lean_inc_ref(v_toApplicative_1959_);
v_toBind_1960_ = lean_ctor_get(v_inst_1957_, 1);
lean_inc(v_toBind_1960_);
lean_dec_ref(v_inst_1957_);
v_toPure_1961_ = lean_ctor_get(v_toApplicative_1959_, 1);
lean_inc(v_toPure_1961_);
lean_dec_ref(v_toApplicative_1959_);
v___x_1962_ = lean_box(v_t_1955_);
v___f_1963_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1963_, 0, v_fvarId_1958_);
lean_closure_set(v___f_1963_, 1, v___x_1962_);
lean_closure_set(v___f_1963_, 2, v_toPure_1961_);
v___x_1964_ = lean_apply_4(v_toBind_1960_, lean_box(0), lean_box(0), v_inst_1956_, v___f_1963_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___redArg___boxed(lean_object* v_t_1965_, lean_object* v_inst_1966_, lean_object* v_inst_1967_, lean_object* v_fvarId_1968_){
_start:
{
uint8_t v_t_boxed_1969_; lean_object* v_res_1970_; 
v_t_boxed_1969_ = lean_unbox(v_t_1965_);
v_res_1970_ = l_Lean_Compiler_LCNF_normFVar___redArg(v_t_boxed_1969_, v_inst_1966_, v_inst_1967_, v_fvarId_1968_);
return v_res_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar(lean_object* v_m_1971_, uint8_t v_pu_1972_, uint8_t v_t_1973_, lean_object* v_inst_1974_, lean_object* v_inst_1975_, lean_object* v_fvarId_1976_){
_start:
{
lean_object* v_toApplicative_1977_; lean_object* v_toBind_1978_; lean_object* v_toPure_1979_; lean_object* v___x_1980_; lean_object* v___f_1981_; lean_object* v___x_1982_; 
v_toApplicative_1977_ = lean_ctor_get(v_inst_1975_, 0);
lean_inc_ref(v_toApplicative_1977_);
v_toBind_1978_ = lean_ctor_get(v_inst_1975_, 1);
lean_inc(v_toBind_1978_);
lean_dec_ref(v_inst_1975_);
v_toPure_1979_ = lean_ctor_get(v_toApplicative_1977_, 1);
lean_inc(v_toPure_1979_);
lean_dec_ref(v_toApplicative_1977_);
v___x_1980_ = lean_box(v_t_1973_);
v___f_1981_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFVar___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1981_, 0, v_fvarId_1976_);
lean_closure_set(v___f_1981_, 1, v___x_1980_);
lean_closure_set(v___f_1981_, 2, v_toPure_1979_);
v___x_1982_ = lean_apply_4(v_toBind_1978_, lean_box(0), lean_box(0), v_inst_1974_, v___f_1981_);
return v___x_1982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFVar___boxed(lean_object* v_m_1983_, lean_object* v_pu_1984_, lean_object* v_t_1985_, lean_object* v_inst_1986_, lean_object* v_inst_1987_, lean_object* v_fvarId_1988_){
_start:
{
uint8_t v_pu_boxed_1989_; uint8_t v_t_boxed_1990_; lean_object* v_res_1991_; 
v_pu_boxed_1989_ = lean_unbox(v_pu_1984_);
v_t_boxed_1990_ = lean_unbox(v_t_1985_);
v_res_1991_ = l_Lean_Compiler_LCNF_normFVar(v_m_1983_, v_pu_boxed_1989_, v_t_boxed_1990_, v_inst_1986_, v_inst_1987_, v_fvarId_1988_);
return v_res_1991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___lam__0(uint8_t v_pu_1992_, uint8_t v_t_1993_, lean_object* v_e_1994_, lean_object* v_toPure_1995_, lean_object* v_____do__lift_1996_){
_start:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1997_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_1992_, v_____do__lift_1996_, v_t_1993_, v_e_1994_);
v___x_1998_ = lean_apply_2(v_toPure_1995_, lean_box(0), v___x_1997_);
return v___x_1998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed(lean_object* v_pu_1999_, lean_object* v_t_2000_, lean_object* v_e_2001_, lean_object* v_toPure_2002_, lean_object* v_____do__lift_2003_){
_start:
{
uint8_t v_pu_boxed_2004_; uint8_t v_t_boxed_2005_; lean_object* v_res_2006_; 
v_pu_boxed_2004_ = lean_unbox(v_pu_1999_);
v_t_boxed_2005_ = lean_unbox(v_t_2000_);
v_res_2006_ = l_Lean_Compiler_LCNF_normExpr___redArg___lam__0(v_pu_boxed_2004_, v_t_boxed_2005_, v_e_2001_, v_toPure_2002_, v_____do__lift_2003_);
lean_dec_ref(v_____do__lift_2003_);
return v_res_2006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg(uint8_t v_pu_2007_, uint8_t v_t_2008_, lean_object* v_inst_2009_, lean_object* v_inst_2010_, lean_object* v_e_2011_){
_start:
{
lean_object* v_toApplicative_2012_; lean_object* v_toBind_2013_; lean_object* v_toPure_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___f_2017_; lean_object* v___x_2018_; 
v_toApplicative_2012_ = lean_ctor_get(v_inst_2010_, 0);
lean_inc_ref(v_toApplicative_2012_);
v_toBind_2013_ = lean_ctor_get(v_inst_2010_, 1);
lean_inc(v_toBind_2013_);
lean_dec_ref(v_inst_2010_);
v_toPure_2014_ = lean_ctor_get(v_toApplicative_2012_, 1);
lean_inc(v_toPure_2014_);
lean_dec_ref(v_toApplicative_2012_);
v___x_2015_ = lean_box(v_pu_2007_);
v___x_2016_ = lean_box(v_t_2008_);
v___f_2017_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2017_, 0, v___x_2015_);
lean_closure_set(v___f_2017_, 1, v___x_2016_);
lean_closure_set(v___f_2017_, 2, v_e_2011_);
lean_closure_set(v___f_2017_, 3, v_toPure_2014_);
v___x_2018_ = lean_apply_4(v_toBind_2013_, lean_box(0), lean_box(0), v_inst_2009_, v___f_2017_);
return v___x_2018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___redArg___boxed(lean_object* v_pu_2019_, lean_object* v_t_2020_, lean_object* v_inst_2021_, lean_object* v_inst_2022_, lean_object* v_e_2023_){
_start:
{
uint8_t v_pu_boxed_2024_; uint8_t v_t_boxed_2025_; lean_object* v_res_2026_; 
v_pu_boxed_2024_ = lean_unbox(v_pu_2019_);
v_t_boxed_2025_ = lean_unbox(v_t_2020_);
v_res_2026_ = l_Lean_Compiler_LCNF_normExpr___redArg(v_pu_boxed_2024_, v_t_boxed_2025_, v_inst_2021_, v_inst_2022_, v_e_2023_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr(lean_object* v_m_2027_, uint8_t v_pu_2028_, uint8_t v_t_2029_, lean_object* v_inst_2030_, lean_object* v_inst_2031_, lean_object* v_e_2032_){
_start:
{
lean_object* v_toApplicative_2033_; lean_object* v_toBind_2034_; lean_object* v_toPure_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___f_2038_; lean_object* v___x_2039_; 
v_toApplicative_2033_ = lean_ctor_get(v_inst_2031_, 0);
lean_inc_ref(v_toApplicative_2033_);
v_toBind_2034_ = lean_ctor_get(v_inst_2031_, 1);
lean_inc(v_toBind_2034_);
lean_dec_ref(v_inst_2031_);
v_toPure_2035_ = lean_ctor_get(v_toApplicative_2033_, 1);
lean_inc(v_toPure_2035_);
lean_dec_ref(v_toApplicative_2033_);
v___x_2036_ = lean_box(v_pu_2028_);
v___x_2037_ = lean_box(v_t_2029_);
v___f_2038_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normExpr___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2038_, 0, v___x_2036_);
lean_closure_set(v___f_2038_, 1, v___x_2037_);
lean_closure_set(v___f_2038_, 2, v_e_2032_);
lean_closure_set(v___f_2038_, 3, v_toPure_2035_);
v___x_2039_ = lean_apply_4(v_toBind_2034_, lean_box(0), lean_box(0), v_inst_2030_, v___f_2038_);
return v___x_2039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExpr___boxed(lean_object* v_m_2040_, lean_object* v_pu_2041_, lean_object* v_t_2042_, lean_object* v_inst_2043_, lean_object* v_inst_2044_, lean_object* v_e_2045_){
_start:
{
uint8_t v_pu_boxed_2046_; uint8_t v_t_boxed_2047_; lean_object* v_res_2048_; 
v_pu_boxed_2046_ = lean_unbox(v_pu_2041_);
v_t_boxed_2047_ = lean_unbox(v_t_2042_);
v_res_2048_ = l_Lean_Compiler_LCNF_normExpr(v_m_2040_, v_pu_boxed_2046_, v_t_boxed_2047_, v_inst_2043_, v_inst_2044_, v_e_2045_);
return v_res_2048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___lam__0(uint8_t v_pu_2049_, lean_object* v_arg_2050_, uint8_t v_t_2051_, lean_object* v_toPure_2052_, lean_object* v_____do__lift_2053_){
_start:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; 
v___x_2054_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_2049_, v_____do__lift_2053_, v_arg_2050_, v_t_2051_);
v___x_2055_ = lean_apply_2(v_toPure_2052_, lean_box(0), v___x_2054_);
return v___x_2055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed(lean_object* v_pu_2056_, lean_object* v_arg_2057_, lean_object* v_t_2058_, lean_object* v_toPure_2059_, lean_object* v_____do__lift_2060_){
_start:
{
uint8_t v_pu_boxed_2061_; uint8_t v_t_boxed_2062_; lean_object* v_res_2063_; 
v_pu_boxed_2061_ = lean_unbox(v_pu_2056_);
v_t_boxed_2062_ = lean_unbox(v_t_2058_);
v_res_2063_ = l_Lean_Compiler_LCNF_normArg___redArg___lam__0(v_pu_boxed_2061_, v_arg_2057_, v_t_boxed_2062_, v_toPure_2059_, v_____do__lift_2060_);
lean_dec_ref(v_____do__lift_2060_);
return v_res_2063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg(uint8_t v_pu_2064_, uint8_t v_t_2065_, lean_object* v_inst_2066_, lean_object* v_inst_2067_, lean_object* v_arg_2068_){
_start:
{
lean_object* v_toApplicative_2069_; lean_object* v_toBind_2070_; lean_object* v_toPure_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___f_2074_; lean_object* v___x_2075_; 
v_toApplicative_2069_ = lean_ctor_get(v_inst_2067_, 0);
lean_inc_ref(v_toApplicative_2069_);
v_toBind_2070_ = lean_ctor_get(v_inst_2067_, 1);
lean_inc(v_toBind_2070_);
lean_dec_ref(v_inst_2067_);
v_toPure_2071_ = lean_ctor_get(v_toApplicative_2069_, 1);
lean_inc(v_toPure_2071_);
lean_dec_ref(v_toApplicative_2069_);
v___x_2072_ = lean_box(v_pu_2064_);
v___x_2073_ = lean_box(v_t_2065_);
v___f_2074_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2074_, 0, v___x_2072_);
lean_closure_set(v___f_2074_, 1, v_arg_2068_);
lean_closure_set(v___f_2074_, 2, v___x_2073_);
lean_closure_set(v___f_2074_, 3, v_toPure_2071_);
v___x_2075_ = lean_apply_4(v_toBind_2070_, lean_box(0), lean_box(0), v_inst_2066_, v___f_2074_);
return v___x_2075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___redArg___boxed(lean_object* v_pu_2076_, lean_object* v_t_2077_, lean_object* v_inst_2078_, lean_object* v_inst_2079_, lean_object* v_arg_2080_){
_start:
{
uint8_t v_pu_boxed_2081_; uint8_t v_t_boxed_2082_; lean_object* v_res_2083_; 
v_pu_boxed_2081_ = lean_unbox(v_pu_2076_);
v_t_boxed_2082_ = lean_unbox(v_t_2077_);
v_res_2083_ = l_Lean_Compiler_LCNF_normArg___redArg(v_pu_boxed_2081_, v_t_boxed_2082_, v_inst_2078_, v_inst_2079_, v_arg_2080_);
return v_res_2083_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg(lean_object* v_m_2084_, uint8_t v_pu_2085_, uint8_t v_t_2086_, lean_object* v_inst_2087_, lean_object* v_inst_2088_, lean_object* v_arg_2089_){
_start:
{
lean_object* v_toApplicative_2090_; lean_object* v_toBind_2091_; lean_object* v_toPure_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___f_2095_; lean_object* v___x_2096_; 
v_toApplicative_2090_ = lean_ctor_get(v_inst_2088_, 0);
lean_inc_ref(v_toApplicative_2090_);
v_toBind_2091_ = lean_ctor_get(v_inst_2088_, 1);
lean_inc(v_toBind_2091_);
lean_dec_ref(v_inst_2088_);
v_toPure_2092_ = lean_ctor_get(v_toApplicative_2090_, 1);
lean_inc(v_toPure_2092_);
lean_dec_ref(v_toApplicative_2090_);
v___x_2093_ = lean_box(v_pu_2085_);
v___x_2094_ = lean_box(v_t_2086_);
v___f_2095_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normArg___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2095_, 0, v___x_2093_);
lean_closure_set(v___f_2095_, 1, v_arg_2089_);
lean_closure_set(v___f_2095_, 2, v___x_2094_);
lean_closure_set(v___f_2095_, 3, v_toPure_2092_);
v___x_2096_ = lean_apply_4(v_toBind_2091_, lean_box(0), lean_box(0), v_inst_2087_, v___f_2095_);
return v___x_2096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArg___boxed(lean_object* v_m_2097_, lean_object* v_pu_2098_, lean_object* v_t_2099_, lean_object* v_inst_2100_, lean_object* v_inst_2101_, lean_object* v_arg_2102_){
_start:
{
uint8_t v_pu_boxed_2103_; uint8_t v_t_boxed_2104_; lean_object* v_res_2105_; 
v_pu_boxed_2103_ = lean_unbox(v_pu_2098_);
v_t_boxed_2104_ = lean_unbox(v_t_2099_);
v_res_2105_ = l_Lean_Compiler_LCNF_normArg(v_m_2097_, v_pu_boxed_2103_, v_t_boxed_2104_, v_inst_2100_, v_inst_2101_, v_arg_2102_);
return v_res_2105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0(uint8_t v_pu_2106_, lean_object* v_e_2107_, uint8_t v_t_2108_, lean_object* v_toPure_2109_, lean_object* v_____do__lift_2110_){
_start:
{
lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2111_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_2106_, v_____do__lift_2110_, v_e_2107_, v_t_2108_);
v___x_2112_ = lean_apply_2(v_toPure_2109_, lean_box(0), v___x_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed(lean_object* v_pu_2113_, lean_object* v_e_2114_, lean_object* v_t_2115_, lean_object* v_toPure_2116_, lean_object* v_____do__lift_2117_){
_start:
{
uint8_t v_pu_boxed_2118_; uint8_t v_t_boxed_2119_; lean_object* v_res_2120_; 
v_pu_boxed_2118_ = lean_unbox(v_pu_2113_);
v_t_boxed_2119_ = lean_unbox(v_t_2115_);
v_res_2120_ = l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0(v_pu_boxed_2118_, v_e_2114_, v_t_boxed_2119_, v_toPure_2116_, v_____do__lift_2117_);
lean_dec_ref(v_____do__lift_2117_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg(uint8_t v_pu_2121_, uint8_t v_t_2122_, lean_object* v_inst_2123_, lean_object* v_inst_2124_, lean_object* v_e_2125_){
_start:
{
lean_object* v_toApplicative_2126_; lean_object* v_toBind_2127_; lean_object* v_toPure_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___f_2131_; lean_object* v___x_2132_; 
v_toApplicative_2126_ = lean_ctor_get(v_inst_2124_, 0);
lean_inc_ref(v_toApplicative_2126_);
v_toBind_2127_ = lean_ctor_get(v_inst_2124_, 1);
lean_inc(v_toBind_2127_);
lean_dec_ref(v_inst_2124_);
v_toPure_2128_ = lean_ctor_get(v_toApplicative_2126_, 1);
lean_inc(v_toPure_2128_);
lean_dec_ref(v_toApplicative_2126_);
v___x_2129_ = lean_box(v_pu_2121_);
v___x_2130_ = lean_box(v_t_2122_);
v___f_2131_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2131_, 0, v___x_2129_);
lean_closure_set(v___f_2131_, 1, v_e_2125_);
lean_closure_set(v___f_2131_, 2, v___x_2130_);
lean_closure_set(v___f_2131_, 3, v_toPure_2128_);
v___x_2132_ = lean_apply_4(v_toBind_2127_, lean_box(0), lean_box(0), v_inst_2123_, v___f_2131_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___redArg___boxed(lean_object* v_pu_2133_, lean_object* v_t_2134_, lean_object* v_inst_2135_, lean_object* v_inst_2136_, lean_object* v_e_2137_){
_start:
{
uint8_t v_pu_boxed_2138_; uint8_t v_t_boxed_2139_; lean_object* v_res_2140_; 
v_pu_boxed_2138_ = lean_unbox(v_pu_2133_);
v_t_boxed_2139_ = lean_unbox(v_t_2134_);
v_res_2140_ = l_Lean_Compiler_LCNF_normLetValue___redArg(v_pu_boxed_2138_, v_t_boxed_2139_, v_inst_2135_, v_inst_2136_, v_e_2137_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue(lean_object* v_m_2141_, uint8_t v_pu_2142_, uint8_t v_t_2143_, lean_object* v_inst_2144_, lean_object* v_inst_2145_, lean_object* v_e_2146_){
_start:
{
lean_object* v_toApplicative_2147_; lean_object* v_toBind_2148_; lean_object* v_toPure_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___f_2152_; lean_object* v___x_2153_; 
v_toApplicative_2147_ = lean_ctor_get(v_inst_2145_, 0);
lean_inc_ref(v_toApplicative_2147_);
v_toBind_2148_ = lean_ctor_get(v_inst_2145_, 1);
lean_inc(v_toBind_2148_);
lean_dec_ref(v_inst_2145_);
v_toPure_2149_ = lean_ctor_get(v_toApplicative_2147_, 1);
lean_inc(v_toPure_2149_);
lean_dec_ref(v_toApplicative_2147_);
v___x_2150_ = lean_box(v_pu_2142_);
v___x_2151_ = lean_box(v_t_2143_);
v___f_2152_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetValue___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2152_, 0, v___x_2150_);
lean_closure_set(v___f_2152_, 1, v_e_2146_);
lean_closure_set(v___f_2152_, 2, v___x_2151_);
lean_closure_set(v___f_2152_, 3, v_toPure_2149_);
v___x_2153_ = lean_apply_4(v_toBind_2148_, lean_box(0), lean_box(0), v_inst_2144_, v___f_2152_);
return v___x_2153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetValue___boxed(lean_object* v_m_2154_, lean_object* v_pu_2155_, lean_object* v_t_2156_, lean_object* v_inst_2157_, lean_object* v_inst_2158_, lean_object* v_e_2159_){
_start:
{
uint8_t v_pu_boxed_2160_; uint8_t v_t_boxed_2161_; lean_object* v_res_2162_; 
v_pu_boxed_2160_ = lean_unbox(v_pu_2155_);
v_t_boxed_2161_ = lean_unbox(v_t_2156_);
v_res_2162_ = l_Lean_Compiler_LCNF_normLetValue(v_m_2154_, v_pu_boxed_2160_, v_t_boxed_2161_, v_inst_2157_, v_inst_2158_, v_e_2159_);
return v_res_2162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExprCore(uint8_t v_pu_2163_, lean_object* v_s_2164_, lean_object* v_e_2165_, uint8_t v_translator_2166_){
_start:
{
lean_object* v___x_2167_; 
v___x_2167_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_2163_, v_s_2164_, v_translator_2166_, v_e_2165_);
return v___x_2167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normExprCore___boxed(lean_object* v_pu_2168_, lean_object* v_s_2169_, lean_object* v_e_2170_, lean_object* v_translator_2171_){
_start:
{
uint8_t v_pu_boxed_2172_; uint8_t v_translator_boxed_2173_; lean_object* v_res_2174_; 
v_pu_boxed_2172_ = lean_unbox(v_pu_2168_);
v_translator_boxed_2173_ = lean_unbox(v_translator_2171_);
v_res_2174_ = l_Lean_Compiler_LCNF_normExprCore(v_pu_boxed_2172_, v_s_2169_, v_e_2170_, v_translator_boxed_2173_);
lean_dec_ref(v_s_2169_);
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___lam__0(uint8_t v_pu_2175_, lean_object* v_args_2176_, uint8_t v_t_2177_, lean_object* v_toPure_2178_, lean_object* v_____do__lift_2179_){
_start:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2180_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_2175_, v_____do__lift_2179_, v_args_2176_, v_t_2177_);
v___x_2181_ = lean_apply_2(v_toPure_2178_, lean_box(0), v___x_2180_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___lam__0___boxed(lean_object* v_pu_2182_, lean_object* v_args_2183_, lean_object* v_t_2184_, lean_object* v_toPure_2185_, lean_object* v_____do__lift_2186_){
_start:
{
uint8_t v_pu_boxed_2187_; uint8_t v_t_boxed_2188_; lean_object* v_res_2189_; 
v_pu_boxed_2187_ = lean_unbox(v_pu_2182_);
v_t_boxed_2188_ = lean_unbox(v_t_2184_);
v_res_2189_ = l_Lean_Compiler_LCNF_normArgs___redArg___lam__0(v_pu_boxed_2187_, v_args_2183_, v_t_boxed_2188_, v_toPure_2185_, v_____do__lift_2186_);
lean_dec_ref(v_____do__lift_2186_);
return v_res_2189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg(uint8_t v_pu_2190_, uint8_t v_t_2191_, lean_object* v_inst_2192_, lean_object* v_inst_2193_, lean_object* v_args_2194_){
_start:
{
lean_object* v_toApplicative_2195_; lean_object* v_toBind_2196_; lean_object* v_toPure_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___f_2200_; lean_object* v___x_2201_; 
v_toApplicative_2195_ = lean_ctor_get(v_inst_2193_, 0);
lean_inc_ref(v_toApplicative_2195_);
v_toBind_2196_ = lean_ctor_get(v_inst_2193_, 1);
lean_inc(v_toBind_2196_);
lean_dec_ref(v_inst_2193_);
v_toPure_2197_ = lean_ctor_get(v_toApplicative_2195_, 1);
lean_inc(v_toPure_2197_);
lean_dec_ref(v_toApplicative_2195_);
v___x_2198_ = lean_box(v_pu_2190_);
v___x_2199_ = lean_box(v_t_2191_);
v___f_2200_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normArgs___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2200_, 0, v___x_2198_);
lean_closure_set(v___f_2200_, 1, v_args_2194_);
lean_closure_set(v___f_2200_, 2, v___x_2199_);
lean_closure_set(v___f_2200_, 3, v_toPure_2197_);
v___x_2201_ = lean_apply_4(v_toBind_2196_, lean_box(0), lean_box(0), v_inst_2192_, v___f_2200_);
return v___x_2201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___redArg___boxed(lean_object* v_pu_2202_, lean_object* v_t_2203_, lean_object* v_inst_2204_, lean_object* v_inst_2205_, lean_object* v_args_2206_){
_start:
{
uint8_t v_pu_boxed_2207_; uint8_t v_t_boxed_2208_; lean_object* v_res_2209_; 
v_pu_boxed_2207_ = lean_unbox(v_pu_2202_);
v_t_boxed_2208_ = lean_unbox(v_t_2203_);
v_res_2209_ = l_Lean_Compiler_LCNF_normArgs___redArg(v_pu_boxed_2207_, v_t_boxed_2208_, v_inst_2204_, v_inst_2205_, v_args_2206_);
return v_res_2209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs(lean_object* v_m_2210_, uint8_t v_pu_2211_, uint8_t v_t_2212_, lean_object* v_inst_2213_, lean_object* v_inst_2214_, lean_object* v_args_2215_){
_start:
{
lean_object* v___x_2216_; 
v___x_2216_ = l_Lean_Compiler_LCNF_normArgs___redArg(v_pu_2211_, v_t_2212_, v_inst_2213_, v_inst_2214_, v_args_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___boxed(lean_object* v_m_2217_, lean_object* v_pu_2218_, lean_object* v_t_2219_, lean_object* v_inst_2220_, lean_object* v_inst_2221_, lean_object* v_args_2222_){
_start:
{
uint8_t v_pu_boxed_2223_; uint8_t v_t_boxed_2224_; lean_object* v_res_2225_; 
v_pu_boxed_2223_ = lean_unbox(v_pu_2218_);
v_t_boxed_2224_ = lean_unbox(v_t_2219_);
v_res_2225_ = l_Lean_Compiler_LCNF_normArgs(v_m_2217_, v_pu_boxed_2223_, v_t_boxed_2224_, v_inst_2220_, v_inst_2221_, v_args_2222_);
return v_res_2225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object* v_binderName_2226_, lean_object* v_a_2227_){
_start:
{
lean_object* v___x_2229_; lean_object* v_nextIdx_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v_lctx_2233_; lean_object* v_nextIdx_2234_; lean_object* v___x_2236_; uint8_t v_isShared_2237_; uint8_t v_isSharedCheck_2245_; 
v___x_2229_ = lean_st_ref_get(v_a_2227_);
v_nextIdx_2230_ = lean_ctor_get(v___x_2229_, 1);
lean_inc(v_nextIdx_2230_);
lean_dec(v___x_2229_);
v___x_2231_ = l_Lean_Name_num___override(v_binderName_2226_, v_nextIdx_2230_);
v___x_2232_ = lean_st_ref_take(v_a_2227_);
v_lctx_2233_ = lean_ctor_get(v___x_2232_, 0);
v_nextIdx_2234_ = lean_ctor_get(v___x_2232_, 1);
v_isSharedCheck_2245_ = !lean_is_exclusive(v___x_2232_);
if (v_isSharedCheck_2245_ == 0)
{
v___x_2236_ = v___x_2232_;
v_isShared_2237_ = v_isSharedCheck_2245_;
goto v_resetjp_2235_;
}
else
{
lean_inc(v_nextIdx_2234_);
lean_inc(v_lctx_2233_);
lean_dec(v___x_2232_);
v___x_2236_ = lean_box(0);
v_isShared_2237_ = v_isSharedCheck_2245_;
goto v_resetjp_2235_;
}
v_resetjp_2235_:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2241_; 
v___x_2238_ = lean_unsigned_to_nat(1u);
v___x_2239_ = lean_nat_add(v_nextIdx_2234_, v___x_2238_);
lean_dec(v_nextIdx_2234_);
if (v_isShared_2237_ == 0)
{
lean_ctor_set(v___x_2236_, 1, v___x_2239_);
v___x_2241_ = v___x_2236_;
goto v_reusejp_2240_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v_lctx_2233_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v___x_2239_);
v___x_2241_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2240_;
}
v_reusejp_2240_:
{
lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2242_ = lean_st_ref_put(v_a_2227_, v___x_2241_);
v___x_2243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2243_, 0, v___x_2231_);
return v___x_2243_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___redArg___boxed(lean_object* v_binderName_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_){
_start:
{
lean_object* v_res_2249_; 
v_res_2249_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_binderName_2246_, v_a_2247_);
lean_dec(v_a_2247_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName(lean_object* v_binderName_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_, lean_object* v_a_2254_){
_start:
{
lean_object* v___x_2256_; 
v___x_2256_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_binderName_2250_, v_a_2252_);
return v___x_2256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshBinderName___boxed(lean_object* v_binderName_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_){
_start:
{
lean_object* v_res_2263_; 
v_res_2263_ = l_Lean_Compiler_LCNF_mkFreshBinderName(v_binderName_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_);
lean_dec(v_a_2261_);
lean_dec_ref(v_a_2260_);
lean_dec(v_a_2259_);
lean_dec_ref(v_a_2258_);
return v_res_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(lean_object* v_binderName_2264_, lean_object* v_baseName_2265_, lean_object* v_a_2266_){
_start:
{
uint8_t v___x_2268_; 
v___x_2268_ = l_Lean_Name_isAnonymous(v_binderName_2264_);
if (v___x_2268_ == 0)
{
lean_object* v___x_2269_; 
lean_dec(v_baseName_2265_);
v___x_2269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2269_, 0, v_binderName_2264_);
return v___x_2269_;
}
else
{
lean_object* v___x_2270_; 
lean_dec(v_binderName_2264_);
v___x_2270_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_baseName_2265_, v_a_2266_);
return v___x_2270_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg___boxed(lean_object* v_binderName_2271_, lean_object* v_baseName_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_){
_start:
{
lean_object* v_res_2275_; 
v_res_2275_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2271_, v_baseName_2272_, v_a_2273_);
lean_dec(v_a_2273_);
return v_res_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous(lean_object* v_binderName_2276_, lean_object* v_baseName_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_){
_start:
{
lean_object* v___x_2283_; 
v___x_2283_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2276_, v_baseName_2277_, v_a_2279_);
return v___x_2283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ensureNotAnonymous___boxed(lean_object* v_binderName_2284_, lean_object* v_baseName_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_){
_start:
{
lean_object* v_res_2291_; 
v_res_2291_ = l_Lean_Compiler_LCNF_ensureNotAnonymous(v_binderName_2284_, v_baseName_2285_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_);
lean_dec(v_a_2289_);
lean_dec_ref(v_a_2288_);
lean_dec(v_a_2287_);
lean_dec_ref(v_a_2286_);
return v_res_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(lean_object* v___y_2292_){
_start:
{
lean_object* v___x_2294_; lean_object* v_ngen_2295_; lean_object* v_namePrefix_2296_; lean_object* v_idx_2297_; lean_object* v___x_2299_; uint8_t v_isShared_2300_; uint8_t v_isSharedCheck_2327_; 
v___x_2294_ = lean_st_ref_get(v___y_2292_);
v_ngen_2295_ = lean_ctor_get(v___x_2294_, 2);
lean_inc_ref(v_ngen_2295_);
lean_dec(v___x_2294_);
v_namePrefix_2296_ = lean_ctor_get(v_ngen_2295_, 0);
v_idx_2297_ = lean_ctor_get(v_ngen_2295_, 1);
v_isSharedCheck_2327_ = !lean_is_exclusive(v_ngen_2295_);
if (v_isSharedCheck_2327_ == 0)
{
v___x_2299_ = v_ngen_2295_;
v_isShared_2300_ = v_isSharedCheck_2327_;
goto v_resetjp_2298_;
}
else
{
lean_inc(v_idx_2297_);
lean_inc(v_namePrefix_2296_);
lean_dec(v_ngen_2295_);
v___x_2299_ = lean_box(0);
v_isShared_2300_ = v_isSharedCheck_2327_;
goto v_resetjp_2298_;
}
v_resetjp_2298_:
{
lean_object* v_r_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2305_; 
lean_inc(v_idx_2297_);
lean_inc(v_namePrefix_2296_);
v_r_2301_ = l_Lean_Name_num___override(v_namePrefix_2296_, v_idx_2297_);
v___x_2302_ = lean_unsigned_to_nat(1u);
v___x_2303_ = lean_nat_add(v_idx_2297_, v___x_2302_);
lean_dec(v_idx_2297_);
if (v_isShared_2300_ == 0)
{
lean_ctor_set(v___x_2299_, 1, v___x_2303_);
v___x_2305_ = v___x_2299_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_namePrefix_2296_);
lean_ctor_set(v_reuseFailAlloc_2326_, 1, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
lean_object* v___x_2306_; lean_object* v_env_2307_; lean_object* v_nextMacroScope_2308_; lean_object* v_auxDeclNGen_2309_; lean_object* v_traceState_2310_; lean_object* v_cache_2311_; lean_object* v_recordedDeps_2312_; lean_object* v_messages_2313_; lean_object* v_infoState_2314_; lean_object* v_snapshotTasks_2315_; lean_object* v___x_2317_; uint8_t v_isShared_2318_; uint8_t v_isSharedCheck_2324_; 
v___x_2306_ = lean_st_ref_take(v___y_2292_);
v_env_2307_ = lean_ctor_get(v___x_2306_, 0);
v_nextMacroScope_2308_ = lean_ctor_get(v___x_2306_, 1);
v_auxDeclNGen_2309_ = lean_ctor_get(v___x_2306_, 3);
v_traceState_2310_ = lean_ctor_get(v___x_2306_, 4);
v_cache_2311_ = lean_ctor_get(v___x_2306_, 5);
v_recordedDeps_2312_ = lean_ctor_get(v___x_2306_, 6);
v_messages_2313_ = lean_ctor_get(v___x_2306_, 7);
v_infoState_2314_ = lean_ctor_get(v___x_2306_, 8);
v_snapshotTasks_2315_ = lean_ctor_get(v___x_2306_, 9);
v_isSharedCheck_2324_ = !lean_is_exclusive(v___x_2306_);
if (v_isSharedCheck_2324_ == 0)
{
lean_object* v_unused_2325_; 
v_unused_2325_ = lean_ctor_get(v___x_2306_, 2);
lean_dec(v_unused_2325_);
v___x_2317_ = v___x_2306_;
v_isShared_2318_ = v_isSharedCheck_2324_;
goto v_resetjp_2316_;
}
else
{
lean_inc(v_snapshotTasks_2315_);
lean_inc(v_infoState_2314_);
lean_inc(v_messages_2313_);
lean_inc(v_recordedDeps_2312_);
lean_inc(v_cache_2311_);
lean_inc(v_traceState_2310_);
lean_inc(v_auxDeclNGen_2309_);
lean_inc(v_nextMacroScope_2308_);
lean_inc(v_env_2307_);
lean_dec(v___x_2306_);
v___x_2317_ = lean_box(0);
v_isShared_2318_ = v_isSharedCheck_2324_;
goto v_resetjp_2316_;
}
v_resetjp_2316_:
{
lean_object* v___x_2320_; 
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 2, v___x_2305_);
v___x_2320_ = v___x_2317_;
goto v_reusejp_2319_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v_env_2307_);
lean_ctor_set(v_reuseFailAlloc_2323_, 1, v_nextMacroScope_2308_);
lean_ctor_set(v_reuseFailAlloc_2323_, 2, v___x_2305_);
lean_ctor_set(v_reuseFailAlloc_2323_, 3, v_auxDeclNGen_2309_);
lean_ctor_set(v_reuseFailAlloc_2323_, 4, v_traceState_2310_);
lean_ctor_set(v_reuseFailAlloc_2323_, 5, v_cache_2311_);
lean_ctor_set(v_reuseFailAlloc_2323_, 6, v_recordedDeps_2312_);
lean_ctor_set(v_reuseFailAlloc_2323_, 7, v_messages_2313_);
lean_ctor_set(v_reuseFailAlloc_2323_, 8, v_infoState_2314_);
lean_ctor_set(v_reuseFailAlloc_2323_, 9, v_snapshotTasks_2315_);
v___x_2320_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2319_;
}
v_reusejp_2319_:
{
lean_object* v___x_2321_; lean_object* v___x_2322_; 
v___x_2321_ = lean_st_ref_put(v___y_2292_, v___x_2320_);
v___x_2322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2322_, 0, v_r_2301_);
return v___x_2322_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg___boxed(lean_object* v___y_2328_, lean_object* v___y_2329_){
_start:
{
lean_object* v_res_2330_; 
v_res_2330_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(v___y_2328_);
lean_dec(v___y_2328_);
return v_res_2330_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_){
_start:
{
lean_object* v___x_2336_; lean_object* v_a_2337_; lean_object* v___x_2339_; uint8_t v_isShared_2340_; uint8_t v_isSharedCheck_2344_; 
v___x_2336_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(v___y_2334_);
v_a_2337_ = lean_ctor_get(v___x_2336_, 0);
v_isSharedCheck_2344_ = !lean_is_exclusive(v___x_2336_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2339_ = v___x_2336_;
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
else
{
lean_inc(v_a_2337_);
lean_dec(v___x_2336_);
v___x_2339_ = lean_box(0);
v_isShared_2340_ = v_isSharedCheck_2344_;
goto v_resetjp_2338_;
}
v_resetjp_2338_:
{
lean_object* v___x_2342_; 
if (v_isShared_2340_ == 0)
{
v___x_2342_ = v___x_2339_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v_a_2337_);
v___x_2342_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
return v___x_2342_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0___boxed(lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_){
_start:
{
lean_object* v_res_2350_; 
v_res_2350_ = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_);
lean_dec(v___y_2348_);
lean_dec_ref(v___y_2347_);
lean_dec(v___y_2346_);
lean_dec_ref(v___y_2345_);
return v_res_2350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkParam(uint8_t v_pu_2354_, lean_object* v_binderName_2355_, lean_object* v_type_2356_, uint8_t v_borrow_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_){
_start:
{
lean_object* v___x_2363_; 
v___x_2363_ = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v_a_2358_, v_a_2359_, v_a_2360_, v_a_2361_);
if (lean_ptr_tag(v___x_2363_) == 0)
{
lean_object* v_a_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v_a_2367_; lean_object* v___x_2369_; uint8_t v_isShared_2370_; uint8_t v_isSharedCheck_2387_; 
v_a_2364_ = lean_ctor_get(v___x_2363_, 0);
lean_inc(v_a_2364_);
lean_dec_ref_known(v___x_2363_, 1);
v___x_2365_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkParam___closed__1));
v___x_2366_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2355_, v___x_2365_, v_a_2359_);
v_a_2367_ = lean_ctor_get(v___x_2366_, 0);
v_isSharedCheck_2387_ = !lean_is_exclusive(v___x_2366_);
if (v_isSharedCheck_2387_ == 0)
{
v___x_2369_ = v___x_2366_;
v_isShared_2370_ = v_isSharedCheck_2387_;
goto v_resetjp_2368_;
}
else
{
lean_inc(v_a_2367_);
lean_dec(v___x_2366_);
v___x_2369_ = lean_box(0);
v_isShared_2370_ = v_isSharedCheck_2387_;
goto v_resetjp_2368_;
}
v_resetjp_2368_:
{
lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v_lctx_2373_; lean_object* v_nextIdx_2374_; lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2386_; 
v___x_2371_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2371_, 0, v_a_2364_);
lean_ctor_set(v___x_2371_, 1, v_a_2367_);
lean_ctor_set(v___x_2371_, 2, v_type_2356_);
lean_ctor_set_uint8(v___x_2371_, sizeof(void*)*3, v_borrow_2357_);
v___x_2372_ = lean_st_ref_take(v_a_2359_);
v_lctx_2373_ = lean_ctor_get(v___x_2372_, 0);
v_nextIdx_2374_ = lean_ctor_get(v___x_2372_, 1);
v_isSharedCheck_2386_ = !lean_is_exclusive(v___x_2372_);
if (v_isSharedCheck_2386_ == 0)
{
v___x_2376_ = v___x_2372_;
v_isShared_2377_ = v_isSharedCheck_2386_;
goto v_resetjp_2375_;
}
else
{
lean_inc(v_nextIdx_2374_);
lean_inc(v_lctx_2373_);
lean_dec(v___x_2372_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2386_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
lean_object* v___x_2378_; lean_object* v___x_2380_; 
lean_inc_ref(v___x_2371_);
v___x_2378_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_2354_, v_lctx_2373_, v___x_2371_);
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 0, v___x_2378_);
v___x_2380_ = v___x_2376_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v___x_2378_);
lean_ctor_set(v_reuseFailAlloc_2385_, 1, v_nextIdx_2374_);
v___x_2380_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
lean_object* v___x_2381_; lean_object* v___x_2383_; 
v___x_2381_ = lean_st_ref_put(v_a_2359_, v___x_2380_);
if (v_isShared_2370_ == 0)
{
lean_ctor_set(v___x_2369_, 0, v___x_2371_);
v___x_2383_ = v___x_2369_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2384_; 
v_reuseFailAlloc_2384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2384_, 0, v___x_2371_);
v___x_2383_ = v_reuseFailAlloc_2384_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
return v___x_2383_;
}
}
}
}
}
else
{
lean_object* v_a_2388_; lean_object* v___x_2390_; uint8_t v_isShared_2391_; uint8_t v_isSharedCheck_2395_; 
lean_dec_ref(v_type_2356_);
lean_dec(v_binderName_2355_);
v_a_2388_ = lean_ctor_get(v___x_2363_, 0);
v_isSharedCheck_2395_ = !lean_is_exclusive(v___x_2363_);
if (v_isSharedCheck_2395_ == 0)
{
v___x_2390_ = v___x_2363_;
v_isShared_2391_ = v_isSharedCheck_2395_;
goto v_resetjp_2389_;
}
else
{
lean_inc(v_a_2388_);
lean_dec(v___x_2363_);
v___x_2390_ = lean_box(0);
v_isShared_2391_ = v_isSharedCheck_2395_;
goto v_resetjp_2389_;
}
v_resetjp_2389_:
{
lean_object* v___x_2393_; 
if (v_isShared_2391_ == 0)
{
v___x_2393_ = v___x_2390_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2394_; 
v_reuseFailAlloc_2394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2394_, 0, v_a_2388_);
v___x_2393_ = v_reuseFailAlloc_2394_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
return v___x_2393_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkParam___boxed(lean_object* v_pu_2396_, lean_object* v_binderName_2397_, lean_object* v_type_2398_, lean_object* v_borrow_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_){
_start:
{
uint8_t v_pu_boxed_2405_; uint8_t v_borrow_boxed_2406_; lean_object* v_res_2407_; 
v_pu_boxed_2405_ = lean_unbox(v_pu_2396_);
v_borrow_boxed_2406_ = lean_unbox(v_borrow_2399_);
v_res_2407_ = l_Lean_Compiler_LCNF_mkParam(v_pu_boxed_2405_, v_binderName_2397_, v_type_2398_, v_borrow_boxed_2406_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_);
lean_dec(v_a_2403_);
lean_dec_ref(v_a_2402_);
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
return v_res_2407_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0(lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_){
_start:
{
lean_object* v___x_2413_; 
v___x_2413_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___redArg(v___y_2411_);
return v___x_2413_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0___boxed(lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_){
_start:
{
lean_object* v_res_2419_; 
v_res_2419_ = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0_spec__0(v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_);
lean_dec(v___y_2417_);
lean_dec_ref(v___y_2416_);
lean_dec(v___y_2415_);
lean_dec_ref(v___y_2414_);
return v_res_2419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDecl(uint8_t v_pu_2423_, lean_object* v_binderName_2424_, lean_object* v_type_2425_, lean_object* v_value_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_){
_start:
{
lean_object* v___x_2432_; 
v___x_2432_ = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_);
if (lean_ptr_tag(v___x_2432_) == 0)
{
lean_object* v_a_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v_a_2436_; lean_object* v___x_2438_; uint8_t v_isShared_2439_; uint8_t v_isSharedCheck_2456_; 
v_a_2433_ = lean_ctor_get(v___x_2432_, 0);
lean_inc(v_a_2433_);
lean_dec_ref_known(v___x_2432_, 1);
v___x_2434_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkLetDecl___closed__1));
v___x_2435_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2424_, v___x_2434_, v_a_2428_);
v_a_2436_ = lean_ctor_get(v___x_2435_, 0);
v_isSharedCheck_2456_ = !lean_is_exclusive(v___x_2435_);
if (v_isSharedCheck_2456_ == 0)
{
v___x_2438_ = v___x_2435_;
v_isShared_2439_ = v_isSharedCheck_2456_;
goto v_resetjp_2437_;
}
else
{
lean_inc(v_a_2436_);
lean_dec(v___x_2435_);
v___x_2438_ = lean_box(0);
v_isShared_2439_ = v_isSharedCheck_2456_;
goto v_resetjp_2437_;
}
v_resetjp_2437_:
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v_lctx_2442_; lean_object* v_nextIdx_2443_; lean_object* v___x_2445_; uint8_t v_isShared_2446_; uint8_t v_isSharedCheck_2455_; 
v___x_2440_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2440_, 0, v_a_2433_);
lean_ctor_set(v___x_2440_, 1, v_a_2436_);
lean_ctor_set(v___x_2440_, 2, v_type_2425_);
lean_ctor_set(v___x_2440_, 3, v_value_2426_);
v___x_2441_ = lean_st_ref_take(v_a_2428_);
v_lctx_2442_ = lean_ctor_get(v___x_2441_, 0);
v_nextIdx_2443_ = lean_ctor_get(v___x_2441_, 1);
v_isSharedCheck_2455_ = !lean_is_exclusive(v___x_2441_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2445_ = v___x_2441_;
v_isShared_2446_ = v_isSharedCheck_2455_;
goto v_resetjp_2444_;
}
else
{
lean_inc(v_nextIdx_2443_);
lean_inc(v_lctx_2442_);
lean_dec(v___x_2441_);
v___x_2445_ = lean_box(0);
v_isShared_2446_ = v_isSharedCheck_2455_;
goto v_resetjp_2444_;
}
v_resetjp_2444_:
{
lean_object* v___x_2447_; lean_object* v___x_2449_; 
lean_inc_ref(v___x_2440_);
v___x_2447_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v_pu_2423_, v_lctx_2442_, v___x_2440_);
if (v_isShared_2446_ == 0)
{
lean_ctor_set(v___x_2445_, 0, v___x_2447_);
v___x_2449_ = v___x_2445_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v___x_2447_);
lean_ctor_set(v_reuseFailAlloc_2454_, 1, v_nextIdx_2443_);
v___x_2449_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
lean_object* v___x_2450_; lean_object* v___x_2452_; 
v___x_2450_ = lean_st_ref_put(v_a_2428_, v___x_2449_);
if (v_isShared_2439_ == 0)
{
lean_ctor_set(v___x_2438_, 0, v___x_2440_);
v___x_2452_ = v___x_2438_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v___x_2440_);
v___x_2452_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
return v___x_2452_;
}
}
}
}
}
else
{
lean_object* v_a_2457_; lean_object* v___x_2459_; uint8_t v_isShared_2460_; uint8_t v_isSharedCheck_2464_; 
lean_dec(v_value_2426_);
lean_dec_ref(v_type_2425_);
lean_dec(v_binderName_2424_);
v_a_2457_ = lean_ctor_get(v___x_2432_, 0);
v_isSharedCheck_2464_ = !lean_is_exclusive(v___x_2432_);
if (v_isSharedCheck_2464_ == 0)
{
v___x_2459_ = v___x_2432_;
v_isShared_2460_ = v_isSharedCheck_2464_;
goto v_resetjp_2458_;
}
else
{
lean_inc(v_a_2457_);
lean_dec(v___x_2432_);
v___x_2459_ = lean_box(0);
v_isShared_2460_ = v_isSharedCheck_2464_;
goto v_resetjp_2458_;
}
v_resetjp_2458_:
{
lean_object* v___x_2462_; 
if (v_isShared_2460_ == 0)
{
v___x_2462_ = v___x_2459_;
goto v_reusejp_2461_;
}
else
{
lean_object* v_reuseFailAlloc_2463_; 
v_reuseFailAlloc_2463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2463_, 0, v_a_2457_);
v___x_2462_ = v_reuseFailAlloc_2463_;
goto v_reusejp_2461_;
}
v_reusejp_2461_:
{
return v___x_2462_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDecl___boxed(lean_object* v_pu_2465_, lean_object* v_binderName_2466_, lean_object* v_type_2467_, lean_object* v_value_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_){
_start:
{
uint8_t v_pu_boxed_2474_; lean_object* v_res_2475_; 
v_pu_boxed_2474_ = lean_unbox(v_pu_2465_);
v_res_2475_ = l_Lean_Compiler_LCNF_mkLetDecl(v_pu_boxed_2474_, v_binderName_2466_, v_type_2467_, v_value_2468_, v_a_2469_, v_a_2470_, v_a_2471_, v_a_2472_);
lean_dec(v_a_2472_);
lean_dec_ref(v_a_2471_);
lean_dec(v_a_2470_);
lean_dec_ref(v_a_2469_);
return v_res_2475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFunDecl(uint8_t v_pu_2479_, lean_object* v_binderName_2480_, lean_object* v_type_2481_, lean_object* v_params_2482_, lean_object* v_value_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_){
_start:
{
lean_object* v___x_2489_; 
v___x_2489_ = l_Lean_mkFreshFVarId___at___00Lean_Compiler_LCNF_mkParam_spec__0(v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_);
if (lean_ptr_tag(v___x_2489_) == 0)
{
lean_object* v_a_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v_a_2493_; lean_object* v___x_2495_; uint8_t v_isShared_2496_; uint8_t v_isSharedCheck_2513_; 
v_a_2490_ = lean_ctor_get(v___x_2489_, 0);
lean_inc(v_a_2490_);
lean_dec_ref_known(v___x_2489_, 1);
v___x_2491_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkFunDecl___closed__1));
v___x_2492_ = l_Lean_Compiler_LCNF_ensureNotAnonymous___redArg(v_binderName_2480_, v___x_2491_, v_a_2485_);
v_a_2493_ = lean_ctor_get(v___x_2492_, 0);
v_isSharedCheck_2513_ = !lean_is_exclusive(v___x_2492_);
if (v_isSharedCheck_2513_ == 0)
{
v___x_2495_ = v___x_2492_;
v_isShared_2496_ = v_isSharedCheck_2513_;
goto v_resetjp_2494_;
}
else
{
lean_inc(v_a_2493_);
lean_dec(v___x_2492_);
v___x_2495_ = lean_box(0);
v_isShared_2496_ = v_isSharedCheck_2513_;
goto v_resetjp_2494_;
}
v_resetjp_2494_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v_lctx_2499_; lean_object* v_nextIdx_2500_; lean_object* v___x_2502_; uint8_t v_isShared_2503_; uint8_t v_isSharedCheck_2512_; 
v___x_2497_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2497_, 0, v_a_2490_);
lean_ctor_set(v___x_2497_, 1, v_a_2493_);
lean_ctor_set(v___x_2497_, 2, v_params_2482_);
lean_ctor_set(v___x_2497_, 3, v_type_2481_);
lean_ctor_set(v___x_2497_, 4, v_value_2483_);
v___x_2498_ = lean_st_ref_take(v_a_2485_);
v_lctx_2499_ = lean_ctor_get(v___x_2498_, 0);
v_nextIdx_2500_ = lean_ctor_get(v___x_2498_, 1);
v_isSharedCheck_2512_ = !lean_is_exclusive(v___x_2498_);
if (v_isSharedCheck_2512_ == 0)
{
v___x_2502_ = v___x_2498_;
v_isShared_2503_ = v_isSharedCheck_2512_;
goto v_resetjp_2501_;
}
else
{
lean_inc(v_nextIdx_2500_);
lean_inc(v_lctx_2499_);
lean_dec(v___x_2498_);
v___x_2502_ = lean_box(0);
v_isShared_2503_ = v_isSharedCheck_2512_;
goto v_resetjp_2501_;
}
v_resetjp_2501_:
{
lean_object* v___x_2504_; lean_object* v___x_2506_; 
lean_inc_ref(v___x_2497_);
v___x_2504_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v_pu_2479_, v_lctx_2499_, v___x_2497_);
if (v_isShared_2503_ == 0)
{
lean_ctor_set(v___x_2502_, 0, v___x_2504_);
v___x_2506_ = v___x_2502_;
goto v_reusejp_2505_;
}
else
{
lean_object* v_reuseFailAlloc_2511_; 
v_reuseFailAlloc_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2511_, 0, v___x_2504_);
lean_ctor_set(v_reuseFailAlloc_2511_, 1, v_nextIdx_2500_);
v___x_2506_ = v_reuseFailAlloc_2511_;
goto v_reusejp_2505_;
}
v_reusejp_2505_:
{
lean_object* v___x_2507_; lean_object* v___x_2509_; 
v___x_2507_ = lean_st_ref_put(v_a_2485_, v___x_2506_);
if (v_isShared_2496_ == 0)
{
lean_ctor_set(v___x_2495_, 0, v___x_2497_);
v___x_2509_ = v___x_2495_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v___x_2497_);
v___x_2509_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
return v___x_2509_;
}
}
}
}
}
else
{
lean_object* v_a_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2521_; 
lean_dec_ref(v_value_2483_);
lean_dec_ref(v_params_2482_);
lean_dec_ref(v_type_2481_);
lean_dec(v_binderName_2480_);
v_a_2514_ = lean_ctor_get(v___x_2489_, 0);
v_isSharedCheck_2521_ = !lean_is_exclusive(v___x_2489_);
if (v_isSharedCheck_2521_ == 0)
{
v___x_2516_ = v___x_2489_;
v_isShared_2517_ = v_isSharedCheck_2521_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_a_2514_);
lean_dec(v___x_2489_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2521_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v___x_2519_; 
if (v_isShared_2517_ == 0)
{
v___x_2519_ = v___x_2516_;
goto v_reusejp_2518_;
}
else
{
lean_object* v_reuseFailAlloc_2520_; 
v_reuseFailAlloc_2520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2520_, 0, v_a_2514_);
v___x_2519_ = v_reuseFailAlloc_2520_;
goto v_reusejp_2518_;
}
v_reusejp_2518_:
{
return v___x_2519_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFunDecl___boxed(lean_object* v_pu_2522_, lean_object* v_binderName_2523_, lean_object* v_type_2524_, lean_object* v_params_2525_, lean_object* v_value_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_){
_start:
{
uint8_t v_pu_boxed_2532_; lean_object* v_res_2533_; 
v_pu_boxed_2532_ = lean_unbox(v_pu_2522_);
v_res_2533_ = l_Lean_Compiler_LCNF_mkFunDecl(v_pu_boxed_2532_, v_binderName_2523_, v_type_2524_, v_params_2525_, v_value_2526_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_);
lean_dec(v_a_2530_);
lean_dec_ref(v_a_2529_);
lean_dec(v_a_2528_);
lean_dec_ref(v_a_2527_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDeclErased(uint8_t v_pu_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_){
_start:
{
lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v_a_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; 
v___x_2540_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkLetDecl___closed__1));
v___x_2541_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_2540_, v_a_2536_);
v_a_2542_ = lean_ctor_get(v___x_2541_, 0);
lean_inc(v_a_2542_);
lean_dec_ref(v___x_2541_);
v___x_2543_ = l_Lean_Compiler_LCNF_erasedExpr;
v___x_2544_ = lean_box(1);
v___x_2545_ = l_Lean_Compiler_LCNF_mkLetDecl(v_pu_2534_, v_a_2542_, v___x_2543_, v___x_2544_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_);
return v___x_2545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkLetDeclErased___boxed(lean_object* v_pu_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_){
_start:
{
uint8_t v_pu_boxed_2552_; lean_object* v_res_2553_; 
v_pu_boxed_2552_ = lean_unbox(v_pu_2546_);
v_res_2553_ = l_Lean_Compiler_LCNF_mkLetDeclErased(v_pu_boxed_2552_, v_a_2547_, v_a_2548_, v_a_2549_, v_a_2550_);
lean_dec(v_a_2550_);
lean_dec_ref(v_a_2549_);
lean_dec(v_a_2548_);
lean_dec_ref(v_a_2547_);
return v_res_2553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkReturnErased(uint8_t v_pu_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_){
_start:
{
lean_object* v___x_2560_; 
v___x_2560_ = l_Lean_Compiler_LCNF_mkLetDeclErased(v_pu_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_);
if (lean_ptr_tag(v___x_2560_) == 0)
{
lean_object* v_a_2561_; lean_object* v___x_2563_; uint8_t v_isShared_2564_; uint8_t v_isSharedCheck_2571_; 
v_a_2561_ = lean_ctor_get(v___x_2560_, 0);
v_isSharedCheck_2571_ = !lean_is_exclusive(v___x_2560_);
if (v_isSharedCheck_2571_ == 0)
{
v___x_2563_ = v___x_2560_;
v_isShared_2564_ = v_isSharedCheck_2571_;
goto v_resetjp_2562_;
}
else
{
lean_inc(v_a_2561_);
lean_dec(v___x_2560_);
v___x_2563_ = lean_box(0);
v_isShared_2564_ = v_isSharedCheck_2571_;
goto v_resetjp_2562_;
}
v_resetjp_2562_:
{
lean_object* v_fvarId_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2569_; 
v_fvarId_2565_ = lean_ctor_get(v_a_2561_, 0);
lean_inc(v_fvarId_2565_);
v___x_2566_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_2566_, 0, v_fvarId_2565_);
v___x_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2567_, 0, v_a_2561_);
lean_ctor_set(v___x_2567_, 1, v___x_2566_);
if (v_isShared_2564_ == 0)
{
lean_ctor_set(v___x_2563_, 0, v___x_2567_);
v___x_2569_ = v___x_2563_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v___x_2567_);
v___x_2569_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
return v___x_2569_;
}
}
}
else
{
lean_object* v_a_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2579_; 
v_a_2572_ = lean_ctor_get(v___x_2560_, 0);
v_isSharedCheck_2579_ = !lean_is_exclusive(v___x_2560_);
if (v_isSharedCheck_2579_ == 0)
{
v___x_2574_ = v___x_2560_;
v_isShared_2575_ = v_isSharedCheck_2579_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_a_2572_);
lean_dec(v___x_2560_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2579_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v___x_2577_; 
if (v_isShared_2575_ == 0)
{
v___x_2577_ = v___x_2574_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v_a_2572_);
v___x_2577_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
return v___x_2577_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkReturnErased___boxed(lean_object* v_pu_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_){
_start:
{
uint8_t v_pu_boxed_2586_; lean_object* v_res_2587_; 
v_pu_boxed_2586_ = lean_unbox(v_pu_2580_);
v_res_2587_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_boxed_2586_, v_a_2581_, v_a_2582_, v_a_2583_, v_a_2584_);
lean_dec(v_a_2584_);
lean_dec_ref(v_a_2583_);
lean_dec(v_a_2582_);
lean_dec_ref(v_a_2581_);
return v_res_2587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(uint8_t v_pu_2588_, lean_object* v_p_2589_, lean_object* v_type_2590_, lean_object* v_a_2591_){
_start:
{
lean_object* v_fvarId_2593_; lean_object* v_binderName_2594_; lean_object* v_type_2595_; uint8_t v_borrow_2596_; size_t v___x_2597_; size_t v___x_2598_; uint8_t v___x_2599_; 
v_fvarId_2593_ = lean_ctor_get(v_p_2589_, 0);
v_binderName_2594_ = lean_ctor_get(v_p_2589_, 1);
v_type_2595_ = lean_ctor_get(v_p_2589_, 2);
v_borrow_2596_ = lean_ctor_get_uint8(v_p_2589_, sizeof(void*)*3);
v___x_2597_ = lean_ptr_addr(v_type_2590_);
v___x_2598_ = lean_ptr_addr(v_type_2595_);
v___x_2599_ = lean_usize_dec_eq(v___x_2597_, v___x_2598_);
if (v___x_2599_ == 0)
{
lean_object* v___x_2601_; uint8_t v_isShared_2602_; uint8_t v_isSharedCheck_2619_; 
lean_inc(v_binderName_2594_);
lean_inc(v_fvarId_2593_);
v_isSharedCheck_2619_ = !lean_is_exclusive(v_p_2589_);
if (v_isSharedCheck_2619_ == 0)
{
lean_object* v_unused_2620_; lean_object* v_unused_2621_; lean_object* v_unused_2622_; 
v_unused_2620_ = lean_ctor_get(v_p_2589_, 2);
lean_dec(v_unused_2620_);
v_unused_2621_ = lean_ctor_get(v_p_2589_, 1);
lean_dec(v_unused_2621_);
v_unused_2622_ = lean_ctor_get(v_p_2589_, 0);
lean_dec(v_unused_2622_);
v___x_2601_ = v_p_2589_;
v_isShared_2602_ = v_isSharedCheck_2619_;
goto v_resetjp_2600_;
}
else
{
lean_dec(v_p_2589_);
v___x_2601_ = lean_box(0);
v_isShared_2602_ = v_isSharedCheck_2619_;
goto v_resetjp_2600_;
}
v_resetjp_2600_:
{
lean_object* v_p_2604_; 
if (v_isShared_2602_ == 0)
{
lean_ctor_set(v___x_2601_, 2, v_type_2590_);
v_p_2604_ = v___x_2601_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v_fvarId_2593_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v_binderName_2594_);
lean_ctor_set(v_reuseFailAlloc_2618_, 2, v_type_2590_);
lean_ctor_set_uint8(v_reuseFailAlloc_2618_, sizeof(void*)*3, v_borrow_2596_);
v_p_2604_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
lean_object* v___x_2605_; lean_object* v_lctx_2606_; lean_object* v_nextIdx_2607_; lean_object* v___x_2609_; uint8_t v_isShared_2610_; uint8_t v_isSharedCheck_2617_; 
v___x_2605_ = lean_st_ref_take(v_a_2591_);
v_lctx_2606_ = lean_ctor_get(v___x_2605_, 0);
v_nextIdx_2607_ = lean_ctor_get(v___x_2605_, 1);
v_isSharedCheck_2617_ = !lean_is_exclusive(v___x_2605_);
if (v_isSharedCheck_2617_ == 0)
{
v___x_2609_ = v___x_2605_;
v_isShared_2610_ = v_isSharedCheck_2617_;
goto v_resetjp_2608_;
}
else
{
lean_inc(v_nextIdx_2607_);
lean_inc(v_lctx_2606_);
lean_dec(v___x_2605_);
v___x_2609_ = lean_box(0);
v_isShared_2610_ = v_isSharedCheck_2617_;
goto v_resetjp_2608_;
}
v_resetjp_2608_:
{
lean_object* v___x_2611_; lean_object* v___x_2613_; 
lean_inc_ref(v_p_2604_);
v___x_2611_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_2588_, v_lctx_2606_, v_p_2604_);
if (v_isShared_2610_ == 0)
{
lean_ctor_set(v___x_2609_, 0, v___x_2611_);
v___x_2613_ = v___x_2609_;
goto v_reusejp_2612_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v___x_2611_);
lean_ctor_set(v_reuseFailAlloc_2616_, 1, v_nextIdx_2607_);
v___x_2613_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2612_;
}
v_reusejp_2612_:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2614_ = lean_st_ref_put(v_a_2591_, v___x_2613_);
v___x_2615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2615_, 0, v_p_2604_);
return v___x_2615_;
}
}
}
}
}
else
{
lean_object* v___x_2623_; 
lean_dec_ref(v_type_2590_);
v___x_2623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2623_, 0, v_p_2589_);
return v___x_2623_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg___boxed(lean_object* v_pu_2624_, lean_object* v_p_2625_, lean_object* v_type_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_){
_start:
{
uint8_t v_pu_boxed_2629_; lean_object* v_res_2630_; 
v_pu_boxed_2629_ = lean_unbox(v_pu_2624_);
v_res_2630_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_boxed_2629_, v_p_2625_, v_type_2626_, v_a_2627_);
lean_dec(v_a_2627_);
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp(uint8_t v_pu_2631_, lean_object* v_p_2632_, lean_object* v_type_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v___x_2639_; 
v___x_2639_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_2631_, v_p_2632_, v_type_2633_, v_a_2635_);
return v___x_2639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed(lean_object* v_pu_2640_, lean_object* v_p_2641_, lean_object* v_type_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_){
_start:
{
uint8_t v_pu_boxed_2648_; lean_object* v_res_2649_; 
v_pu_boxed_2648_ = lean_unbox(v_pu_2640_);
v_res_2649_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp(v_pu_boxed_2648_, v_p_2641_, v_type_2642_, v_a_2643_, v_a_2644_, v_a_2645_, v_a_2646_);
lean_dec(v_a_2646_);
lean_dec_ref(v_a_2645_);
lean_dec(v_a_2644_);
lean_dec_ref(v_a_2643_);
return v_res_2649_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(uint8_t v_pu_2650_, lean_object* v_p_2651_, uint8_t v_borrow_2652_, lean_object* v_a_2653_){
_start:
{
lean_object* v_fvarId_2655_; lean_object* v_binderName_2656_; lean_object* v_type_2657_; uint8_t v_borrow_2658_; 
v_fvarId_2655_ = lean_ctor_get(v_p_2651_, 0);
v_binderName_2656_ = lean_ctor_get(v_p_2651_, 1);
v_type_2657_ = lean_ctor_get(v_p_2651_, 2);
v_borrow_2658_ = lean_ctor_get_uint8(v_p_2651_, sizeof(void*)*3);
if (v_borrow_2658_ == 0)
{
if (v_borrow_2652_ == 0)
{
lean_object* v___x_2674_; 
v___x_2674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2674_, 0, v_p_2651_);
return v___x_2674_;
}
else
{
lean_inc_ref(v_type_2657_);
lean_inc(v_binderName_2656_);
lean_inc(v_fvarId_2655_);
lean_dec_ref(v_p_2651_);
goto v___jp_2659_;
}
}
else
{
if (v_borrow_2652_ == 0)
{
lean_inc_ref(v_type_2657_);
lean_inc(v_binderName_2656_);
lean_inc(v_fvarId_2655_);
lean_dec_ref(v_p_2651_);
goto v___jp_2659_;
}
else
{
lean_object* v___x_2675_; 
v___x_2675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2675_, 0, v_p_2651_);
return v___x_2675_;
}
}
v___jp_2659_:
{
lean_object* v_p_2660_; lean_object* v___x_2661_; lean_object* v_lctx_2662_; lean_object* v_nextIdx_2663_; lean_object* v___x_2665_; uint8_t v_isShared_2666_; uint8_t v_isSharedCheck_2673_; 
v_p_2660_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_p_2660_, 0, v_fvarId_2655_);
lean_ctor_set(v_p_2660_, 1, v_binderName_2656_);
lean_ctor_set(v_p_2660_, 2, v_type_2657_);
lean_ctor_set_uint8(v_p_2660_, sizeof(void*)*3, v_borrow_2652_);
v___x_2661_ = lean_st_ref_take(v_a_2653_);
v_lctx_2662_ = lean_ctor_get(v___x_2661_, 0);
v_nextIdx_2663_ = lean_ctor_get(v___x_2661_, 1);
v_isSharedCheck_2673_ = !lean_is_exclusive(v___x_2661_);
if (v_isSharedCheck_2673_ == 0)
{
v___x_2665_ = v___x_2661_;
v_isShared_2666_ = v_isSharedCheck_2673_;
goto v_resetjp_2664_;
}
else
{
lean_inc(v_nextIdx_2663_);
lean_inc(v_lctx_2662_);
lean_dec(v___x_2661_);
v___x_2665_ = lean_box(0);
v_isShared_2666_ = v_isSharedCheck_2673_;
goto v_resetjp_2664_;
}
v_resetjp_2664_:
{
lean_object* v___x_2667_; lean_object* v___x_2669_; 
lean_inc_ref(v_p_2660_);
v___x_2667_ = l_Lean_Compiler_LCNF_LCtx_addParam(v_pu_2650_, v_lctx_2662_, v_p_2660_);
if (v_isShared_2666_ == 0)
{
lean_ctor_set(v___x_2665_, 0, v___x_2667_);
v___x_2669_ = v___x_2665_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v___x_2667_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v_nextIdx_2663_);
v___x_2669_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
lean_object* v___x_2670_; lean_object* v___x_2671_; 
v___x_2670_ = lean_st_ref_put(v_a_2653_, v___x_2669_);
v___x_2671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2671_, 0, v_p_2660_);
return v___x_2671_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg___boxed(lean_object* v_pu_2676_, lean_object* v_p_2677_, lean_object* v_borrow_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_){
_start:
{
uint8_t v_pu_boxed_2681_; uint8_t v_borrow_boxed_2682_; lean_object* v_res_2683_; 
v_pu_boxed_2681_ = lean_unbox(v_pu_2676_);
v_borrow_boxed_2682_ = lean_unbox(v_borrow_2678_);
v_res_2683_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(v_pu_boxed_2681_, v_p_2677_, v_borrow_boxed_2682_, v_a_2679_);
lean_dec(v_a_2679_);
return v_res_2683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp(uint8_t v_pu_2684_, lean_object* v_p_2685_, uint8_t v_borrow_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_){
_start:
{
lean_object* v___x_2692_; 
v___x_2692_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(v_pu_2684_, v_p_2685_, v_borrow_2686_, v_a_2688_);
return v___x_2692_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___boxed(lean_object* v_pu_2693_, lean_object* v_p_2694_, lean_object* v_borrow_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_){
_start:
{
uint8_t v_pu_boxed_2701_; uint8_t v_borrow_boxed_2702_; lean_object* v_res_2703_; 
v_pu_boxed_2701_ = lean_unbox(v_pu_2693_);
v_borrow_boxed_2702_ = lean_unbox(v_borrow_2695_);
v_res_2703_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp(v_pu_boxed_2701_, v_p_2694_, v_borrow_boxed_2702_, v_a_2696_, v_a_2697_, v_a_2698_, v_a_2699_);
lean_dec(v_a_2699_);
lean_dec_ref(v_a_2698_);
lean_dec(v_a_2697_);
lean_dec_ref(v_a_2696_);
return v_res_2703_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t v_pu_2704_, lean_object* v_decl_2705_, lean_object* v_type_2706_, lean_object* v_value_2707_, lean_object* v_a_2708_){
_start:
{
lean_object* v_fvarId_2710_; lean_object* v_binderName_2711_; lean_object* v_type_2712_; lean_object* v_value_2713_; size_t v___x_2729_; size_t v___x_2730_; uint8_t v___x_2731_; 
v_fvarId_2710_ = lean_ctor_get(v_decl_2705_, 0);
v_binderName_2711_ = lean_ctor_get(v_decl_2705_, 1);
v_type_2712_ = lean_ctor_get(v_decl_2705_, 2);
v_value_2713_ = lean_ctor_get(v_decl_2705_, 3);
v___x_2729_ = lean_ptr_addr(v_type_2706_);
v___x_2730_ = lean_ptr_addr(v_type_2712_);
v___x_2731_ = lean_usize_dec_eq(v___x_2729_, v___x_2730_);
if (v___x_2731_ == 0)
{
lean_inc(v_binderName_2711_);
lean_inc(v_fvarId_2710_);
lean_dec_ref(v_decl_2705_);
goto v___jp_2714_;
}
else
{
size_t v___x_2732_; size_t v___x_2733_; uint8_t v___x_2734_; 
v___x_2732_ = lean_ptr_addr(v_value_2707_);
v___x_2733_ = lean_ptr_addr(v_value_2713_);
v___x_2734_ = lean_usize_dec_eq(v___x_2732_, v___x_2733_);
if (v___x_2734_ == 0)
{
lean_inc(v_binderName_2711_);
lean_inc(v_fvarId_2710_);
lean_dec_ref(v_decl_2705_);
goto v___jp_2714_;
}
else
{
lean_object* v___x_2735_; 
lean_dec(v_value_2707_);
lean_dec_ref(v_type_2706_);
v___x_2735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2735_, 0, v_decl_2705_);
return v___x_2735_;
}
}
v___jp_2714_:
{
lean_object* v_decl_2715_; lean_object* v___x_2716_; lean_object* v_lctx_2717_; lean_object* v_nextIdx_2718_; lean_object* v___x_2720_; uint8_t v_isShared_2721_; uint8_t v_isSharedCheck_2728_; 
v_decl_2715_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_decl_2715_, 0, v_fvarId_2710_);
lean_ctor_set(v_decl_2715_, 1, v_binderName_2711_);
lean_ctor_set(v_decl_2715_, 2, v_type_2706_);
lean_ctor_set(v_decl_2715_, 3, v_value_2707_);
v___x_2716_ = lean_st_ref_take(v_a_2708_);
v_lctx_2717_ = lean_ctor_get(v___x_2716_, 0);
v_nextIdx_2718_ = lean_ctor_get(v___x_2716_, 1);
v_isSharedCheck_2728_ = !lean_is_exclusive(v___x_2716_);
if (v_isSharedCheck_2728_ == 0)
{
v___x_2720_ = v___x_2716_;
v_isShared_2721_ = v_isSharedCheck_2728_;
goto v_resetjp_2719_;
}
else
{
lean_inc(v_nextIdx_2718_);
lean_inc(v_lctx_2717_);
lean_dec(v___x_2716_);
v___x_2720_ = lean_box(0);
v_isShared_2721_ = v_isSharedCheck_2728_;
goto v_resetjp_2719_;
}
v_resetjp_2719_:
{
lean_object* v___x_2722_; lean_object* v___x_2724_; 
lean_inc_ref(v_decl_2715_);
v___x_2722_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v_pu_2704_, v_lctx_2717_, v_decl_2715_);
if (v_isShared_2721_ == 0)
{
lean_ctor_set(v___x_2720_, 0, v___x_2722_);
v___x_2724_ = v___x_2720_;
goto v_reusejp_2723_;
}
else
{
lean_object* v_reuseFailAlloc_2727_; 
v_reuseFailAlloc_2727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2727_, 0, v___x_2722_);
lean_ctor_set(v_reuseFailAlloc_2727_, 1, v_nextIdx_2718_);
v___x_2724_ = v_reuseFailAlloc_2727_;
goto v_reusejp_2723_;
}
v_reusejp_2723_:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; 
v___x_2725_ = lean_st_ref_put(v_a_2708_, v___x_2724_);
v___x_2726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2726_, 0, v_decl_2715_);
return v___x_2726_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg___boxed(lean_object* v_pu_2736_, lean_object* v_decl_2737_, lean_object* v_type_2738_, lean_object* v_value_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_){
_start:
{
uint8_t v_pu_boxed_2742_; lean_object* v_res_2743_; 
v_pu_boxed_2742_ = lean_unbox(v_pu_2736_);
v_res_2743_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_boxed_2742_, v_decl_2737_, v_type_2738_, v_value_2739_, v_a_2740_);
lean_dec(v_a_2740_);
return v_res_2743_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp(uint8_t v_pu_2744_, lean_object* v_decl_2745_, lean_object* v_type_2746_, lean_object* v_value_2747_, lean_object* v_a_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_){
_start:
{
lean_object* v___x_2753_; 
v___x_2753_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_2744_, v_decl_2745_, v_type_2746_, v_value_2747_, v_a_2749_);
return v___x_2753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed(lean_object* v_pu_2754_, lean_object* v_decl_2755_, lean_object* v_type_2756_, lean_object* v_value_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_){
_start:
{
uint8_t v_pu_boxed_2763_; lean_object* v_res_2764_; 
v_pu_boxed_2763_ = lean_unbox(v_pu_2754_);
v_res_2764_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp(v_pu_boxed_2763_, v_decl_2755_, v_type_2756_, v_value_2757_, v_a_2758_, v_a_2759_, v_a_2760_, v_a_2761_);
lean_dec(v_a_2761_);
lean_dec_ref(v_a_2760_);
lean_dec(v_a_2759_);
lean_dec_ref(v_a_2758_);
return v_res_2764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t v_pu_2765_, lean_object* v_decl_2766_, lean_object* v_value_2767_, lean_object* v_a_2768_){
_start:
{
lean_object* v_type_2770_; lean_object* v___x_2771_; 
v_type_2770_ = lean_ctor_get(v_decl_2766_, 2);
lean_inc_ref(v_type_2770_);
v___x_2771_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_2765_, v_decl_2766_, v_type_2770_, v_value_2767_, v_a_2768_);
return v___x_2771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg___boxed(lean_object* v_pu_2772_, lean_object* v_decl_2773_, lean_object* v_value_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_){
_start:
{
uint8_t v_pu_boxed_2777_; lean_object* v_res_2778_; 
v_pu_boxed_2777_ = lean_unbox(v_pu_2772_);
v_res_2778_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v_pu_boxed_2777_, v_decl_2773_, v_value_2774_, v_a_2775_);
lean_dec(v_a_2775_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue(uint8_t v_pu_2779_, lean_object* v_decl_2780_, lean_object* v_value_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_){
_start:
{
lean_object* v___x_2787_; 
v___x_2787_ = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v_pu_2779_, v_decl_2780_, v_value_2781_, v_a_2783_);
return v___x_2787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_updateValue___boxed(lean_object* v_pu_2788_, lean_object* v_decl_2789_, lean_object* v_value_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_){
_start:
{
uint8_t v_pu_boxed_2796_; lean_object* v_res_2797_; 
v_pu_boxed_2796_ = lean_unbox(v_pu_2788_);
v_res_2797_ = l_Lean_Compiler_LCNF_LetDecl_updateValue(v_pu_boxed_2796_, v_decl_2789_, v_value_2790_, v_a_2791_, v_a_2792_, v_a_2793_, v_a_2794_);
lean_dec(v_a_2794_);
lean_dec_ref(v_a_2793_);
lean_dec(v_a_2792_);
lean_dec_ref(v_a_2791_);
return v_res_2797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t v_pu_2798_, lean_object* v_decl_2799_, lean_object* v_type_2800_, lean_object* v_params_2801_, lean_object* v_value_2802_, lean_object* v_a_2803_){
_start:
{
lean_object* v_fvarId_2805_; lean_object* v_binderName_2806_; lean_object* v_params_2807_; lean_object* v_type_2808_; lean_object* v_value_2809_; size_t v___x_2825_; size_t v___x_2826_; uint8_t v___x_2827_; 
v_fvarId_2805_ = lean_ctor_get(v_decl_2799_, 0);
v_binderName_2806_ = lean_ctor_get(v_decl_2799_, 1);
v_params_2807_ = lean_ctor_get(v_decl_2799_, 2);
v_type_2808_ = lean_ctor_get(v_decl_2799_, 3);
v_value_2809_ = lean_ctor_get(v_decl_2799_, 4);
v___x_2825_ = lean_ptr_addr(v_type_2800_);
v___x_2826_ = lean_ptr_addr(v_type_2808_);
v___x_2827_ = lean_usize_dec_eq(v___x_2825_, v___x_2826_);
if (v___x_2827_ == 0)
{
lean_inc(v_binderName_2806_);
lean_inc(v_fvarId_2805_);
lean_dec_ref(v_decl_2799_);
goto v___jp_2810_;
}
else
{
size_t v___x_2828_; size_t v___x_2829_; uint8_t v___x_2830_; 
v___x_2828_ = lean_ptr_addr(v_params_2801_);
v___x_2829_ = lean_ptr_addr(v_params_2807_);
v___x_2830_ = lean_usize_dec_eq(v___x_2828_, v___x_2829_);
if (v___x_2830_ == 0)
{
lean_inc(v_binderName_2806_);
lean_inc(v_fvarId_2805_);
lean_dec_ref(v_decl_2799_);
goto v___jp_2810_;
}
else
{
size_t v___x_2831_; size_t v___x_2832_; uint8_t v___x_2833_; 
v___x_2831_ = lean_ptr_addr(v_value_2802_);
v___x_2832_ = lean_ptr_addr(v_value_2809_);
v___x_2833_ = lean_usize_dec_eq(v___x_2831_, v___x_2832_);
if (v___x_2833_ == 0)
{
lean_inc(v_binderName_2806_);
lean_inc(v_fvarId_2805_);
lean_dec_ref(v_decl_2799_);
goto v___jp_2810_;
}
else
{
lean_object* v___x_2834_; 
lean_dec_ref(v_value_2802_);
lean_dec_ref(v_params_2801_);
lean_dec_ref(v_type_2800_);
v___x_2834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2834_, 0, v_decl_2799_);
return v___x_2834_;
}
}
}
v___jp_2810_:
{
lean_object* v_decl_2811_; lean_object* v___x_2812_; lean_object* v_lctx_2813_; lean_object* v_nextIdx_2814_; lean_object* v___x_2816_; uint8_t v_isShared_2817_; uint8_t v_isSharedCheck_2824_; 
v_decl_2811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_decl_2811_, 0, v_fvarId_2805_);
lean_ctor_set(v_decl_2811_, 1, v_binderName_2806_);
lean_ctor_set(v_decl_2811_, 2, v_params_2801_);
lean_ctor_set(v_decl_2811_, 3, v_type_2800_);
lean_ctor_set(v_decl_2811_, 4, v_value_2802_);
v___x_2812_ = lean_st_ref_take(v_a_2803_);
v_lctx_2813_ = lean_ctor_get(v___x_2812_, 0);
v_nextIdx_2814_ = lean_ctor_get(v___x_2812_, 1);
v_isSharedCheck_2824_ = !lean_is_exclusive(v___x_2812_);
if (v_isSharedCheck_2824_ == 0)
{
v___x_2816_ = v___x_2812_;
v_isShared_2817_ = v_isSharedCheck_2824_;
goto v_resetjp_2815_;
}
else
{
lean_inc(v_nextIdx_2814_);
lean_inc(v_lctx_2813_);
lean_dec(v___x_2812_);
v___x_2816_ = lean_box(0);
v_isShared_2817_ = v_isSharedCheck_2824_;
goto v_resetjp_2815_;
}
v_resetjp_2815_:
{
lean_object* v___x_2818_; lean_object* v___x_2820_; 
lean_inc_ref(v_decl_2811_);
v___x_2818_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v_pu_2798_, v_lctx_2813_, v_decl_2811_);
if (v_isShared_2817_ == 0)
{
lean_ctor_set(v___x_2816_, 0, v___x_2818_);
v___x_2820_ = v___x_2816_;
goto v_reusejp_2819_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v___x_2818_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_nextIdx_2814_);
v___x_2820_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2819_;
}
v_reusejp_2819_:
{
lean_object* v___x_2821_; lean_object* v___x_2822_; 
v___x_2821_ = lean_st_ref_put(v_a_2803_, v___x_2820_);
v___x_2822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2822_, 0, v_decl_2811_);
return v___x_2822_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg___boxed(lean_object* v_pu_2835_, lean_object* v_decl_2836_, lean_object* v_type_2837_, lean_object* v_params_2838_, lean_object* v_value_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_){
_start:
{
uint8_t v_pu_boxed_2842_; lean_object* v_res_2843_; 
v_pu_boxed_2842_ = lean_unbox(v_pu_2835_);
v_res_2843_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_boxed_2842_, v_decl_2836_, v_type_2837_, v_params_2838_, v_value_2839_, v_a_2840_);
lean_dec(v_a_2840_);
return v_res_2843_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp(uint8_t v_pu_2844_, lean_object* v_decl_2845_, lean_object* v_type_2846_, lean_object* v_params_2847_, lean_object* v_value_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_){
_start:
{
lean_object* v___x_2854_; 
v___x_2854_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2844_, v_decl_2845_, v_type_2846_, v_params_2847_, v_value_2848_, v_a_2850_);
return v___x_2854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___boxed(lean_object* v_pu_2855_, lean_object* v_decl_2856_, lean_object* v_type_2857_, lean_object* v_params_2858_, lean_object* v_value_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_){
_start:
{
uint8_t v_pu_boxed_2865_; lean_object* v_res_2866_; 
v_pu_boxed_2865_ = lean_unbox(v_pu_2855_);
v_res_2866_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp(v_pu_boxed_2865_, v_decl_2856_, v_type_2857_, v_params_2858_, v_value_2859_, v_a_2860_, v_a_2861_, v_a_2862_, v_a_2863_);
lean_dec(v_a_2863_);
lean_dec_ref(v_a_2862_);
lean_dec(v_a_2861_);
lean_dec_ref(v_a_2860_);
return v_res_2866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg(uint8_t v_pu_2867_, lean_object* v_decl_2868_, lean_object* v_type_2869_, lean_object* v_value_2870_, lean_object* v_a_2871_){
_start:
{
lean_object* v_params_2873_; lean_object* v___x_2874_; 
v_params_2873_ = lean_ctor_get(v_decl_2868_, 2);
lean_inc_ref(v_params_2873_);
v___x_2874_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2867_, v_decl_2868_, v_type_2869_, v_params_2873_, v_value_2870_, v_a_2871_);
return v___x_2874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg___boxed(lean_object* v_pu_2875_, lean_object* v_decl_2876_, lean_object* v_type_2877_, lean_object* v_value_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_){
_start:
{
uint8_t v_pu_boxed_2881_; lean_object* v_res_2882_; 
v_pu_boxed_2881_ = lean_unbox(v_pu_2875_);
v_res_2882_ = l_Lean_Compiler_LCNF_FunDecl_update_x27___redArg(v_pu_boxed_2881_, v_decl_2876_, v_type_2877_, v_value_2878_, v_a_2879_);
lean_dec(v_a_2879_);
return v_res_2882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27(uint8_t v_pu_2883_, lean_object* v_decl_2884_, lean_object* v_type_2885_, lean_object* v_value_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_, lean_object* v_a_2889_, lean_object* v_a_2890_){
_start:
{
lean_object* v_params_2892_; lean_object* v___x_2893_; 
v_params_2892_ = lean_ctor_get(v_decl_2884_, 2);
lean_inc_ref(v_params_2892_);
v___x_2893_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2883_, v_decl_2884_, v_type_2885_, v_params_2892_, v_value_2886_, v_a_2888_);
return v___x_2893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_update_x27___boxed(lean_object* v_pu_2894_, lean_object* v_decl_2895_, lean_object* v_type_2896_, lean_object* v_value_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_){
_start:
{
uint8_t v_pu_boxed_2903_; lean_object* v_res_2904_; 
v_pu_boxed_2903_ = lean_unbox(v_pu_2894_);
v_res_2904_ = l_Lean_Compiler_LCNF_FunDecl_update_x27(v_pu_boxed_2903_, v_decl_2895_, v_type_2896_, v_value_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_);
lean_dec(v_a_2901_);
lean_dec_ref(v_a_2900_);
lean_dec(v_a_2899_);
lean_dec_ref(v_a_2898_);
return v_res_2904_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg(uint8_t v_pu_2905_, lean_object* v_decl_2906_, lean_object* v_value_2907_, lean_object* v_a_2908_){
_start:
{
lean_object* v_params_2910_; lean_object* v_type_2911_; lean_object* v___x_2912_; 
v_params_2910_ = lean_ctor_get(v_decl_2906_, 2);
lean_inc_ref(v_params_2910_);
v_type_2911_ = lean_ctor_get(v_decl_2906_, 3);
lean_inc_ref(v_type_2911_);
v___x_2912_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2905_, v_decl_2906_, v_type_2911_, v_params_2910_, v_value_2907_, v_a_2908_);
return v___x_2912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg___boxed(lean_object* v_pu_2913_, lean_object* v_decl_2914_, lean_object* v_value_2915_, lean_object* v_a_2916_, lean_object* v_a_2917_){
_start:
{
uint8_t v_pu_boxed_2918_; lean_object* v_res_2919_; 
v_pu_boxed_2918_ = lean_unbox(v_pu_2913_);
v_res_2919_ = l_Lean_Compiler_LCNF_FunDecl_updateValue___redArg(v_pu_boxed_2918_, v_decl_2914_, v_value_2915_, v_a_2916_);
lean_dec(v_a_2916_);
return v_res_2919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue(uint8_t v_pu_2920_, lean_object* v_decl_2921_, lean_object* v_value_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_){
_start:
{
lean_object* v_params_2928_; lean_object* v_type_2929_; lean_object* v___x_2930_; 
v_params_2928_ = lean_ctor_get(v_decl_2921_, 2);
lean_inc_ref(v_params_2928_);
v_type_2929_ = lean_ctor_get(v_decl_2921_, 3);
lean_inc_ref(v_type_2929_);
v___x_2930_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_2920_, v_decl_2921_, v_type_2929_, v_params_2928_, v_value_2922_, v_a_2924_);
return v___x_2930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_updateValue___boxed(lean_object* v_pu_2931_, lean_object* v_decl_2932_, lean_object* v_value_2933_, lean_object* v_a_2934_, lean_object* v_a_2935_, lean_object* v_a_2936_, lean_object* v_a_2937_, lean_object* v_a_2938_){
_start:
{
uint8_t v_pu_boxed_2939_; lean_object* v_res_2940_; 
v_pu_boxed_2939_ = lean_unbox(v_pu_2931_);
v_res_2940_ = l_Lean_Compiler_LCNF_FunDecl_updateValue(v_pu_boxed_2939_, v_decl_2932_, v_value_2933_, v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_);
lean_dec(v_a_2937_);
lean_dec_ref(v_a_2936_);
lean_dec(v_a_2935_);
lean_dec_ref(v_a_2934_);
return v_res_2940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__0(uint8_t v_pu_2941_, lean_object* v_p_2942_, lean_object* v_inst_2943_, lean_object* v_____do__lift_2944_){
_start:
{
lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2945_ = lean_box(v_pu_2941_);
v___x_2946_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___boxed), 8, 3);
lean_closure_set(v___x_2946_, 0, v___x_2945_);
lean_closure_set(v___x_2946_, 1, v_p_2942_);
lean_closure_set(v___x_2946_, 2, v_____do__lift_2944_);
v___x_2947_ = lean_apply_2(v_inst_2943_, lean_box(0), v___x_2946_);
return v___x_2947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed(lean_object* v_pu_2948_, lean_object* v_p_2949_, lean_object* v_inst_2950_, lean_object* v_____do__lift_2951_){
_start:
{
uint8_t v_pu_boxed_2952_; lean_object* v_res_2953_; 
v_pu_boxed_2952_ = lean_unbox(v_pu_2948_);
v_res_2953_ = l_Lean_Compiler_LCNF_normParam___redArg___lam__0(v_pu_boxed_2952_, v_p_2949_, v_inst_2950_, v_____do__lift_2951_);
return v_res_2953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__1(uint8_t v_pu_2954_, uint8_t v_t_2955_, lean_object* v_type_2956_, lean_object* v_toPure_2957_, lean_object* v_____do__lift_2958_){
_start:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; 
v___x_2959_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_2954_, v_____do__lift_2958_, v_t_2955_, v_type_2956_);
v___x_2960_ = lean_apply_2(v_toPure_2957_, lean_box(0), v___x_2959_);
return v___x_2960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed(lean_object* v_pu_2961_, lean_object* v_t_2962_, lean_object* v_type_2963_, lean_object* v_toPure_2964_, lean_object* v_____do__lift_2965_){
_start:
{
uint8_t v_pu_boxed_2966_; uint8_t v_t_boxed_2967_; lean_object* v_res_2968_; 
v_pu_boxed_2966_ = lean_unbox(v_pu_2961_);
v_t_boxed_2967_ = lean_unbox(v_t_2962_);
v_res_2968_ = l_Lean_Compiler_LCNF_normParam___redArg___lam__1(v_pu_boxed_2966_, v_t_boxed_2967_, v_type_2963_, v_toPure_2964_, v_____do__lift_2965_);
lean_dec_ref(v_____do__lift_2965_);
return v_res_2968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg(uint8_t v_pu_2969_, uint8_t v_t_2970_, lean_object* v_inst_2971_, lean_object* v_inst_2972_, lean_object* v_inst_2973_, lean_object* v_p_2974_){
_start:
{
lean_object* v_toApplicative_2975_; lean_object* v_toBind_2976_; lean_object* v_type_2977_; lean_object* v_toPure_2978_; lean_object* v___x_2979_; lean_object* v___f_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___f_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; 
v_toApplicative_2975_ = lean_ctor_get(v_inst_2972_, 0);
lean_inc_ref(v_toApplicative_2975_);
v_toBind_2976_ = lean_ctor_get(v_inst_2972_, 1);
lean_inc_n(v_toBind_2976_, 2);
lean_dec_ref(v_inst_2972_);
v_type_2977_ = lean_ctor_get(v_p_2974_, 2);
lean_inc_ref(v_type_2977_);
v_toPure_2978_ = lean_ctor_get(v_toApplicative_2975_, 1);
lean_inc(v_toPure_2978_);
lean_dec_ref(v_toApplicative_2975_);
v___x_2979_ = lean_box(v_pu_2969_);
v___f_2980_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2980_, 0, v___x_2979_);
lean_closure_set(v___f_2980_, 1, v_p_2974_);
lean_closure_set(v___f_2980_, 2, v_inst_2971_);
v___x_2981_ = lean_box(v_pu_2969_);
v___x_2982_ = lean_box(v_t_2970_);
v___f_2983_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_2983_, 0, v___x_2981_);
lean_closure_set(v___f_2983_, 1, v___x_2982_);
lean_closure_set(v___f_2983_, 2, v_type_2977_);
lean_closure_set(v___f_2983_, 3, v_toPure_2978_);
v___x_2984_ = lean_apply_4(v_toBind_2976_, lean_box(0), lean_box(0), v_inst_2973_, v___f_2983_);
v___x_2985_ = lean_apply_4(v_toBind_2976_, lean_box(0), lean_box(0), v___x_2984_, v___f_2980_);
return v___x_2985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___redArg___boxed(lean_object* v_pu_2986_, lean_object* v_t_2987_, lean_object* v_inst_2988_, lean_object* v_inst_2989_, lean_object* v_inst_2990_, lean_object* v_p_2991_){
_start:
{
uint8_t v_pu_boxed_2992_; uint8_t v_t_boxed_2993_; lean_object* v_res_2994_; 
v_pu_boxed_2992_ = lean_unbox(v_pu_2986_);
v_t_boxed_2993_ = lean_unbox(v_t_2987_);
v_res_2994_ = l_Lean_Compiler_LCNF_normParam___redArg(v_pu_boxed_2992_, v_t_boxed_2993_, v_inst_2988_, v_inst_2989_, v_inst_2990_, v_p_2991_);
return v_res_2994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam(lean_object* v_m_2995_, uint8_t v_pu_2996_, uint8_t v_t_2997_, lean_object* v_inst_2998_, lean_object* v_inst_2999_, lean_object* v_inst_3000_, lean_object* v_p_3001_){
_start:
{
lean_object* v_toApplicative_3002_; lean_object* v_toBind_3003_; lean_object* v_type_3004_; lean_object* v_toPure_3005_; lean_object* v___x_3006_; lean_object* v___f_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___f_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; 
v_toApplicative_3002_ = lean_ctor_get(v_inst_2999_, 0);
lean_inc_ref(v_toApplicative_3002_);
v_toBind_3003_ = lean_ctor_get(v_inst_2999_, 1);
lean_inc_n(v_toBind_3003_, 2);
lean_dec_ref(v_inst_2999_);
v_type_3004_ = lean_ctor_get(v_p_3001_, 2);
lean_inc_ref(v_type_3004_);
v_toPure_3005_ = lean_ctor_get(v_toApplicative_3002_, 1);
lean_inc(v_toPure_3005_);
lean_dec_ref(v_toApplicative_3002_);
v___x_3006_ = lean_box(v_pu_2996_);
v___f_3007_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3007_, 0, v___x_3006_);
lean_closure_set(v___f_3007_, 1, v_p_3001_);
lean_closure_set(v___f_3007_, 2, v_inst_2998_);
v___x_3008_ = lean_box(v_pu_2996_);
v___x_3009_ = lean_box(v_t_2997_);
v___f_3010_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_3010_, 0, v___x_3008_);
lean_closure_set(v___f_3010_, 1, v___x_3009_);
lean_closure_set(v___f_3010_, 2, v_type_3004_);
lean_closure_set(v___f_3010_, 3, v_toPure_3005_);
v___x_3011_ = lean_apply_4(v_toBind_3003_, lean_box(0), lean_box(0), v_inst_3000_, v___f_3010_);
v___x_3012_ = lean_apply_4(v_toBind_3003_, lean_box(0), lean_box(0), v___x_3011_, v___f_3007_);
return v___x_3012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParam___boxed(lean_object* v_m_3013_, lean_object* v_pu_3014_, lean_object* v_t_3015_, lean_object* v_inst_3016_, lean_object* v_inst_3017_, lean_object* v_inst_3018_, lean_object* v_p_3019_){
_start:
{
uint8_t v_pu_boxed_3020_; uint8_t v_t_boxed_3021_; lean_object* v_res_3022_; 
v_pu_boxed_3020_ = lean_unbox(v_pu_3014_);
v_t_boxed_3021_ = lean_unbox(v_t_3015_);
v_res_3022_ = l_Lean_Compiler_LCNF_normParam(v_m_3013_, v_pu_boxed_3020_, v_t_boxed_3021_, v_inst_3016_, v_inst_3017_, v_inst_3018_, v_p_3019_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___redArg(uint8_t v_pu_3023_, uint8_t v_t_3024_, lean_object* v_inst_3025_, lean_object* v_inst_3026_, lean_object* v_inst_3027_, lean_object* v_ps_3028_){
_start:
{
lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; 
v___x_3029_ = lean_box(v_pu_3023_);
v___x_3030_ = lean_box(v_t_3024_);
lean_inc_ref(v_inst_3026_);
v___x_3031_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___boxed), 7, 6);
lean_closure_set(v___x_3031_, 0, lean_box(0));
lean_closure_set(v___x_3031_, 1, v___x_3029_);
lean_closure_set(v___x_3031_, 2, v___x_3030_);
lean_closure_set(v___x_3031_, 3, v_inst_3025_);
lean_closure_set(v___x_3031_, 4, v_inst_3026_);
lean_closure_set(v___x_3031_, 5, v_inst_3027_);
v___x_3032_ = lean_unsigned_to_nat(0u);
v___x_3033_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go(lean_box(0), lean_box(0), v_inst_3026_, v___x_3031_, v___x_3032_, v_ps_3028_);
return v___x_3033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___redArg___boxed(lean_object* v_pu_3034_, lean_object* v_t_3035_, lean_object* v_inst_3036_, lean_object* v_inst_3037_, lean_object* v_inst_3038_, lean_object* v_ps_3039_){
_start:
{
uint8_t v_pu_boxed_3040_; uint8_t v_t_boxed_3041_; lean_object* v_res_3042_; 
v_pu_boxed_3040_ = lean_unbox(v_pu_3034_);
v_t_boxed_3041_ = lean_unbox(v_t_3035_);
v_res_3042_ = l_Lean_Compiler_LCNF_normParams___redArg(v_pu_boxed_3040_, v_t_boxed_3041_, v_inst_3036_, v_inst_3037_, v_inst_3038_, v_ps_3039_);
return v_res_3042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams(lean_object* v_m_3043_, uint8_t v_pu_3044_, uint8_t v_t_3045_, lean_object* v_inst_3046_, lean_object* v_inst_3047_, lean_object* v_inst_3048_, lean_object* v_ps_3049_){
_start:
{
lean_object* v___x_3050_; 
v___x_3050_ = l_Lean_Compiler_LCNF_normParams___redArg(v_pu_3044_, v_t_3045_, v_inst_3046_, v_inst_3047_, v_inst_3048_, v_ps_3049_);
return v___x_3050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___boxed(lean_object* v_m_3051_, lean_object* v_pu_3052_, lean_object* v_t_3053_, lean_object* v_inst_3054_, lean_object* v_inst_3055_, lean_object* v_inst_3056_, lean_object* v_ps_3057_){
_start:
{
uint8_t v_pu_boxed_3058_; uint8_t v_t_boxed_3059_; lean_object* v_res_3060_; 
v_pu_boxed_3058_ = lean_unbox(v_pu_3052_);
v_t_boxed_3059_ = lean_unbox(v_t_3053_);
v_res_3060_ = l_Lean_Compiler_LCNF_normParams(v_m_3051_, v_pu_boxed_3058_, v_t_boxed_3059_, v_inst_3054_, v_inst_3055_, v_inst_3056_, v_ps_3057_);
return v_res_3060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0(uint8_t v_pu_3061_, lean_object* v_decl_3062_, lean_object* v_____do__lift_3063_, lean_object* v_inst_3064_, lean_object* v_____do__lift_3065_){
_start:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; 
v___x_3066_ = lean_box(v_pu_3061_);
v___x_3067_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___boxed), 9, 4);
lean_closure_set(v___x_3067_, 0, v___x_3066_);
lean_closure_set(v___x_3067_, 1, v_decl_3062_);
lean_closure_set(v___x_3067_, 2, v_____do__lift_3063_);
lean_closure_set(v___x_3067_, 3, v_____do__lift_3065_);
v___x_3068_ = lean_apply_2(v_inst_3064_, lean_box(0), v___x_3067_);
return v___x_3068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0___boxed(lean_object* v_pu_3069_, lean_object* v_decl_3070_, lean_object* v_____do__lift_3071_, lean_object* v_inst_3072_, lean_object* v_____do__lift_3073_){
_start:
{
uint8_t v_pu_boxed_3074_; lean_object* v_res_3075_; 
v_pu_boxed_3074_ = lean_unbox(v_pu_3069_);
v_res_3075_ = l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0(v_pu_boxed_3074_, v_decl_3070_, v_____do__lift_3071_, v_inst_3072_, v_____do__lift_3073_);
return v_res_3075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1(uint8_t v_pu_3076_, lean_object* v_value_3077_, uint8_t v_t_3078_, lean_object* v_toPure_3079_, lean_object* v_____do__lift_3080_){
_start:
{
lean_object* v___x_3081_; lean_object* v___x_3082_; 
v___x_3081_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_3076_, v_____do__lift_3080_, v_value_3077_, v_t_3078_);
v___x_3082_ = lean_apply_2(v_toPure_3079_, lean_box(0), v___x_3081_);
return v___x_3082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1___boxed(lean_object* v_pu_3083_, lean_object* v_value_3084_, lean_object* v_t_3085_, lean_object* v_toPure_3086_, lean_object* v_____do__lift_3087_){
_start:
{
uint8_t v_pu_boxed_3088_; uint8_t v_t_boxed_3089_; lean_object* v_res_3090_; 
v_pu_boxed_3088_ = lean_unbox(v_pu_3083_);
v_t_boxed_3089_ = lean_unbox(v_t_3085_);
v_res_3090_ = l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1(v_pu_boxed_3088_, v_value_3084_, v_t_boxed_3089_, v_toPure_3086_, v_____do__lift_3087_);
lean_dec_ref(v_____do__lift_3087_);
return v_res_3090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2(uint8_t v_pu_3091_, lean_object* v_decl_3092_, lean_object* v_inst_3093_, lean_object* v_value_3094_, uint8_t v_t_3095_, lean_object* v_toPure_3096_, lean_object* v_toBind_3097_, lean_object* v_inst_3098_, lean_object* v_____do__lift_3099_){
_start:
{
lean_object* v___x_3100_; lean_object* v___f_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___f_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; 
v___x_3100_ = lean_box(v_pu_3091_);
v___f_3101_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3101_, 0, v___x_3100_);
lean_closure_set(v___f_3101_, 1, v_decl_3092_);
lean_closure_set(v___f_3101_, 2, v_____do__lift_3099_);
lean_closure_set(v___f_3101_, 3, v_inst_3093_);
v___x_3102_ = lean_box(v_pu_3091_);
v___x_3103_ = lean_box(v_t_3095_);
v___f_3104_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_3104_, 0, v___x_3102_);
lean_closure_set(v___f_3104_, 1, v_value_3094_);
lean_closure_set(v___f_3104_, 2, v___x_3103_);
lean_closure_set(v___f_3104_, 3, v_toPure_3096_);
lean_inc(v_toBind_3097_);
v___x_3105_ = lean_apply_4(v_toBind_3097_, lean_box(0), lean_box(0), v_inst_3098_, v___f_3104_);
v___x_3106_ = lean_apply_4(v_toBind_3097_, lean_box(0), lean_box(0), v___x_3105_, v___f_3101_);
return v___x_3106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2___boxed(lean_object* v_pu_3107_, lean_object* v_decl_3108_, lean_object* v_inst_3109_, lean_object* v_value_3110_, lean_object* v_t_3111_, lean_object* v_toPure_3112_, lean_object* v_toBind_3113_, lean_object* v_inst_3114_, lean_object* v_____do__lift_3115_){
_start:
{
uint8_t v_pu_boxed_3116_; uint8_t v_t_boxed_3117_; lean_object* v_res_3118_; 
v_pu_boxed_3116_ = lean_unbox(v_pu_3107_);
v_t_boxed_3117_ = lean_unbox(v_t_3111_);
v_res_3118_ = l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2(v_pu_boxed_3116_, v_decl_3108_, v_inst_3109_, v_value_3110_, v_t_boxed_3117_, v_toPure_3112_, v_toBind_3113_, v_inst_3114_, v_____do__lift_3115_);
return v_res_3118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg(uint8_t v_pu_3119_, uint8_t v_t_3120_, lean_object* v_inst_3121_, lean_object* v_inst_3122_, lean_object* v_inst_3123_, lean_object* v_decl_3124_){
_start:
{
lean_object* v_toApplicative_3125_; lean_object* v_toBind_3126_; lean_object* v_type_3127_; lean_object* v_value_3128_; lean_object* v_toPure_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___f_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___f_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; 
v_toApplicative_3125_ = lean_ctor_get(v_inst_3122_, 0);
lean_inc_ref(v_toApplicative_3125_);
v_toBind_3126_ = lean_ctor_get(v_inst_3122_, 1);
lean_inc_n(v_toBind_3126_, 3);
lean_dec_ref(v_inst_3122_);
v_type_3127_ = lean_ctor_get(v_decl_3124_, 2);
lean_inc_ref(v_type_3127_);
v_value_3128_ = lean_ctor_get(v_decl_3124_, 3);
lean_inc(v_value_3128_);
v_toPure_3129_ = lean_ctor_get(v_toApplicative_3125_, 1);
lean_inc_n(v_toPure_3129_, 2);
lean_dec_ref(v_toApplicative_3125_);
v___x_3130_ = lean_box(v_pu_3119_);
v___x_3131_ = lean_box(v_t_3120_);
lean_inc(v_inst_3123_);
v___f_3132_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normLetDecl___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_3132_, 0, v___x_3130_);
lean_closure_set(v___f_3132_, 1, v_decl_3124_);
lean_closure_set(v___f_3132_, 2, v_inst_3121_);
lean_closure_set(v___f_3132_, 3, v_value_3128_);
lean_closure_set(v___f_3132_, 4, v___x_3131_);
lean_closure_set(v___f_3132_, 5, v_toPure_3129_);
lean_closure_set(v___f_3132_, 6, v_toBind_3126_);
lean_closure_set(v___f_3132_, 7, v_inst_3123_);
v___x_3133_ = lean_box(v_pu_3119_);
v___x_3134_ = lean_box(v_t_3120_);
v___f_3135_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normParam___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_3135_, 0, v___x_3133_);
lean_closure_set(v___f_3135_, 1, v___x_3134_);
lean_closure_set(v___f_3135_, 2, v_type_3127_);
lean_closure_set(v___f_3135_, 3, v_toPure_3129_);
v___x_3136_ = lean_apply_4(v_toBind_3126_, lean_box(0), lean_box(0), v_inst_3123_, v___f_3135_);
v___x_3137_ = lean_apply_4(v_toBind_3126_, lean_box(0), lean_box(0), v___x_3136_, v___f_3132_);
return v___x_3137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___redArg___boxed(lean_object* v_pu_3138_, lean_object* v_t_3139_, lean_object* v_inst_3140_, lean_object* v_inst_3141_, lean_object* v_inst_3142_, lean_object* v_decl_3143_){
_start:
{
uint8_t v_pu_boxed_3144_; uint8_t v_t_boxed_3145_; lean_object* v_res_3146_; 
v_pu_boxed_3144_ = lean_unbox(v_pu_3138_);
v_t_boxed_3145_ = lean_unbox(v_t_3139_);
v_res_3146_ = l_Lean_Compiler_LCNF_normLetDecl___redArg(v_pu_boxed_3144_, v_t_boxed_3145_, v_inst_3140_, v_inst_3141_, v_inst_3142_, v_decl_3143_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl(lean_object* v_m_3147_, uint8_t v_pu_3148_, uint8_t v_t_3149_, lean_object* v_inst_3150_, lean_object* v_inst_3151_, lean_object* v_inst_3152_, lean_object* v_decl_3153_){
_start:
{
lean_object* v___x_3154_; 
v___x_3154_ = l_Lean_Compiler_LCNF_normLetDecl___redArg(v_pu_3148_, v_t_3149_, v_inst_3150_, v_inst_3151_, v_inst_3152_, v_decl_3153_);
return v___x_3154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___boxed(lean_object* v_m_3155_, lean_object* v_pu_3156_, lean_object* v_t_3157_, lean_object* v_inst_3158_, lean_object* v_inst_3159_, lean_object* v_inst_3160_, lean_object* v_decl_3161_){
_start:
{
uint8_t v_pu_boxed_3162_; uint8_t v_t_boxed_3163_; lean_object* v_res_3164_; 
v_pu_boxed_3162_ = lean_unbox(v_pu_3156_);
v_t_boxed_3163_ = lean_unbox(v_t_3157_);
v_res_3164_ = l_Lean_Compiler_LCNF_normLetDecl(v_m_3155_, v_pu_boxed_3162_, v_t_boxed_3163_, v_inst_3158_, v_inst_3159_, v_inst_3160_, v_decl_3161_);
return v_res_3164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg(){
_start:
{
lean_object* v___x_3166_; lean_object* v_toApplicative_3167_; lean_object* v_toFunctor_3168_; lean_object* v_toSeq_3169_; lean_object* v_toSeqLeft_3170_; lean_object* v_toSeqRight_3171_; lean_object* v___f_3172_; lean_object* v___f_3173_; lean_object* v___f_3174_; lean_object* v___f_3175_; lean_object* v___x_3176_; lean_object* v___f_3177_; lean_object* v___f_3178_; lean_object* v___f_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v_toApplicative_3183_; lean_object* v___x_3185_; uint8_t v_isShared_3186_; uint8_t v_isSharedCheck_3211_; 
v___x_3166_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1, &l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1_once, _init_l_Lean_Compiler_LCNF_instMonadCompilerM___closed__1);
v_toApplicative_3167_ = lean_ctor_get(v___x_3166_, 0);
v_toFunctor_3168_ = lean_ctor_get(v_toApplicative_3167_, 0);
v_toSeq_3169_ = lean_ctor_get(v_toApplicative_3167_, 2);
v_toSeqLeft_3170_ = lean_ctor_get(v_toApplicative_3167_, 3);
v_toSeqRight_3171_ = lean_ctor_get(v_toApplicative_3167_, 4);
v___f_3172_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__2));
v___f_3173_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__3));
lean_inc_ref_n(v_toFunctor_3168_, 2);
v___f_3174_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3174_, 0, v_toFunctor_3168_);
v___f_3175_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3175_, 0, v_toFunctor_3168_);
v___x_3176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3176_, 0, v___f_3174_);
lean_ctor_set(v___x_3176_, 1, v___f_3175_);
lean_inc(v_toSeqRight_3171_);
v___f_3177_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3177_, 0, v_toSeqRight_3171_);
lean_inc(v_toSeqLeft_3170_);
v___f_3178_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3178_, 0, v_toSeqLeft_3170_);
lean_inc(v_toSeq_3169_);
v___f_3179_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3179_, 0, v_toSeq_3169_);
v___x_3180_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3180_, 0, v___x_3176_);
lean_ctor_set(v___x_3180_, 1, v___f_3172_);
lean_ctor_set(v___x_3180_, 2, v___f_3179_);
lean_ctor_set(v___x_3180_, 3, v___f_3178_);
lean_ctor_set(v___x_3180_, 4, v___f_3177_);
v___x_3181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3180_);
lean_ctor_set(v___x_3181_, 1, v___f_3173_);
v___x_3182_ = l_StateRefT_x27_instMonad___redArg(v___x_3181_);
v_toApplicative_3183_ = lean_ctor_get(v___x_3182_, 0);
v_isSharedCheck_3211_ = !lean_is_exclusive(v___x_3182_);
if (v_isSharedCheck_3211_ == 0)
{
lean_object* v_unused_3212_; 
v_unused_3212_ = lean_ctor_get(v___x_3182_, 1);
lean_dec(v_unused_3212_);
v___x_3185_ = v___x_3182_;
v_isShared_3186_ = v_isSharedCheck_3211_;
goto v_resetjp_3184_;
}
else
{
lean_inc(v_toApplicative_3183_);
lean_dec(v___x_3182_);
v___x_3185_ = lean_box(0);
v_isShared_3186_ = v_isSharedCheck_3211_;
goto v_resetjp_3184_;
}
v_resetjp_3184_:
{
lean_object* v_toFunctor_3187_; lean_object* v_toSeq_3188_; lean_object* v_toSeqLeft_3189_; lean_object* v_toSeqRight_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3209_; 
v_toFunctor_3187_ = lean_ctor_get(v_toApplicative_3183_, 0);
v_toSeq_3188_ = lean_ctor_get(v_toApplicative_3183_, 2);
v_toSeqLeft_3189_ = lean_ctor_get(v_toApplicative_3183_, 3);
v_toSeqRight_3190_ = lean_ctor_get(v_toApplicative_3183_, 4);
v_isSharedCheck_3209_ = !lean_is_exclusive(v_toApplicative_3183_);
if (v_isSharedCheck_3209_ == 0)
{
lean_object* v_unused_3210_; 
v_unused_3210_ = lean_ctor_get(v_toApplicative_3183_, 1);
lean_dec(v_unused_3210_);
v___x_3192_ = v_toApplicative_3183_;
v_isShared_3193_ = v_isSharedCheck_3209_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_toSeqRight_3190_);
lean_inc(v_toSeqLeft_3189_);
lean_inc(v_toSeq_3188_);
lean_inc(v_toFunctor_3187_);
lean_dec(v_toApplicative_3183_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3209_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
lean_object* v___f_3194_; lean_object* v___f_3195_; lean_object* v___f_3196_; lean_object* v___f_3197_; lean_object* v___x_3198_; lean_object* v___f_3199_; lean_object* v___f_3200_; lean_object* v___f_3201_; lean_object* v___x_3203_; 
v___f_3194_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__4));
v___f_3195_ = ((lean_object*)(l_Lean_Compiler_LCNF_instMonadCompilerM___closed__5));
lean_inc_ref(v_toFunctor_3187_);
v___f_3196_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3196_, 0, v_toFunctor_3187_);
v___f_3197_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3197_, 0, v_toFunctor_3187_);
v___x_3198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3198_, 0, v___f_3196_);
lean_ctor_set(v___x_3198_, 1, v___f_3197_);
v___f_3199_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3199_, 0, v_toSeqRight_3190_);
v___f_3200_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3200_, 0, v_toSeqLeft_3189_);
v___f_3201_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3201_, 0, v_toSeq_3188_);
if (v_isShared_3193_ == 0)
{
lean_ctor_set(v___x_3192_, 4, v___f_3199_);
lean_ctor_set(v___x_3192_, 3, v___f_3200_);
lean_ctor_set(v___x_3192_, 2, v___f_3201_);
lean_ctor_set(v___x_3192_, 1, v___f_3194_);
lean_ctor_set(v___x_3192_, 0, v___x_3198_);
v___x_3203_ = v___x_3192_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v___x_3198_);
lean_ctor_set(v_reuseFailAlloc_3208_, 1, v___f_3194_);
lean_ctor_set(v_reuseFailAlloc_3208_, 2, v___f_3201_);
lean_ctor_set(v_reuseFailAlloc_3208_, 3, v___f_3200_);
lean_ctor_set(v_reuseFailAlloc_3208_, 4, v___f_3199_);
v___x_3203_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
lean_object* v___x_3205_; 
if (v_isShared_3186_ == 0)
{
lean_ctor_set(v___x_3185_, 1, v___f_3195_);
lean_ctor_set(v___x_3185_, 0, v___x_3203_);
v___x_3205_ = v___x_3185_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v___x_3203_);
lean_ctor_set(v_reuseFailAlloc_3207_, 1, v___f_3195_);
v___x_3205_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
lean_object* v___x_3206_; 
v___x_3206_ = lean_alloc_closure((void*)(l_ReaderT_read___boxed), 4, 3);
lean_closure_set(v___x_3206_, 0, lean_box(0));
lean_closure_set(v___x_3206_, 1, lean_box(0));
lean_closure_set(v___x_3206_, 2, v___x_3205_);
return v___x_3206_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg___boxed(lean_object* v___dummy_3213_){
_start:
{
lean_object* v_res_3214_; 
v_res_3214_ = l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg();
return v_res_3214_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0(void){
_start:
{
lean_object* v___x_3215_; 
v___x_3215_ = l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___redArg();
return v___x_3215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM(uint8_t v_pu_3216_, uint8_t v_t_3217_){
_start:
{
lean_object* v___x_3218_; 
v___x_3218_ = lean_obj_once(&l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0, &l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0_once, _init_l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___closed__0);
return v___x_3218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM___boxed(lean_object* v_pu_3219_, lean_object* v_t_3220_){
_start:
{
uint8_t v_pu_boxed_3221_; uint8_t v_t_boxed_3222_; lean_object* v_res_3223_; 
v_pu_boxed_3221_ = lean_unbox(v_pu_3219_);
v_t_boxed_3222_ = lean_unbox(v_t_3220_);
v_res_3223_ = l_Lean_Compiler_LCNF_instMonadFVarSubstNormalizerM(v_pu_boxed_3221_, v_t_boxed_3222_);
return v_res_3223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___redArg(uint8_t v_pu_3224_, lean_object* v_inst_3225_, lean_object* v_result_3226_, lean_object* v_x_3227_){
_start:
{
if (!lean_is_scalar(v_result_3226_))
{
lean_object* v_fvarId_3228_; lean_object* v___x_3229_; 
lean_dec(v_inst_3225_);
v_fvarId_3228_ = lean_ctor_get(v_result_3226_, 0);
lean_inc(v_fvarId_3228_);
lean_dec_ref_known(v_result_3226_, 1);
v___x_3229_ = lean_apply_1(v_x_3227_, v_fvarId_3228_);
return v___x_3229_;
}
else
{
lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; 
lean_dec(v_x_3227_);
v___x_3230_ = lean_box(v_pu_3224_);
v___x_3231_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_mkReturnErased___boxed), 6, 1);
lean_closure_set(v___x_3231_, 0, v___x_3230_);
v___x_3232_ = lean_apply_2(v_inst_3225_, lean_box(0), v___x_3231_);
return v___x_3232_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___redArg___boxed(lean_object* v_pu_3233_, lean_object* v_inst_3234_, lean_object* v_result_3235_, lean_object* v_x_3236_){
_start:
{
uint8_t v_pu_boxed_3237_; lean_object* v_res_3238_; 
v_pu_boxed_3237_ = lean_unbox(v_pu_3233_);
v_res_3238_ = l_Lean_Compiler_LCNF_withNormFVarResult___redArg(v_pu_boxed_3237_, v_inst_3234_, v_result_3235_, v_x_3236_);
return v_res_3238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult(lean_object* v_m_3239_, uint8_t v_pu_3240_, lean_object* v_inst_3241_, lean_object* v_inst_3242_, lean_object* v_result_3243_, lean_object* v_x_3244_){
_start:
{
if (!lean_is_scalar(v_result_3243_))
{
lean_object* v_fvarId_3245_; lean_object* v___x_3246_; 
lean_dec(v_inst_3241_);
v_fvarId_3245_ = lean_ctor_get(v_result_3243_, 0);
lean_inc(v_fvarId_3245_);
lean_dec_ref_known(v_result_3243_, 1);
v___x_3246_ = lean_apply_1(v_x_3244_, v_fvarId_3245_);
return v___x_3246_;
}
else
{
lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; 
lean_dec(v_x_3244_);
v___x_3247_ = lean_box(v_pu_3240_);
v___x_3248_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_mkReturnErased___boxed), 6, 1);
lean_closure_set(v___x_3248_, 0, v___x_3247_);
v___x_3249_ = lean_apply_2(v_inst_3241_, lean_box(0), v___x_3248_);
return v___x_3249_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_withNormFVarResult___boxed(lean_object* v_m_3250_, lean_object* v_pu_3251_, lean_object* v_inst_3252_, lean_object* v_inst_3253_, lean_object* v_result_3254_, lean_object* v_x_3255_){
_start:
{
uint8_t v_pu_boxed_3256_; lean_object* v_res_3257_; 
v_pu_boxed_3256_ = lean_unbox(v_pu_3251_);
v_res_3257_ = l_Lean_Compiler_LCNF_withNormFVarResult(v_m_3250_, v_pu_boxed_3256_, v_inst_3252_, v_inst_3253_, v_result_3254_, v_x_3255_);
lean_dec_ref(v_inst_3253_);
return v_res_3257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(uint8_t v_pu_3258_, uint8_t v_t_3259_, lean_object* v_args_3260_, lean_object* v___y_3261_){
_start:
{
lean_object* v___x_3263_; lean_object* v___x_3264_; 
v___x_3263_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgsImp(v_pu_3258_, v___y_3261_, v_args_3260_, v_t_3259_);
v___x_3264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3264_, 0, v___x_3263_);
return v___x_3264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg___boxed(lean_object* v_pu_3265_, lean_object* v_t_3266_, lean_object* v_args_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_){
_start:
{
uint8_t v_pu_boxed_3270_; uint8_t v_t_boxed_3271_; lean_object* v_res_3272_; 
v_pu_boxed_3270_ = lean_unbox(v_pu_3265_);
v_t_boxed_3271_ = lean_unbox(v_t_3266_);
v_res_3272_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_boxed_3270_, v_t_boxed_3271_, v_args_3267_, v___y_3268_);
lean_dec_ref(v___y_3268_);
return v_res_3272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(uint8_t v_pu_3273_, uint8_t v_t_3274_, lean_object* v_i_3275_, lean_object* v_as_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_){
_start:
{
lean_object* v___x_3280_; uint8_t v___x_3281_; 
v___x_3280_ = lean_array_get_size(v_as_3276_);
v___x_3281_ = lean_nat_dec_lt(v_i_3275_, v___x_3280_);
if (v___x_3281_ == 0)
{
lean_object* v___x_3282_; 
lean_dec(v_i_3275_);
v___x_3282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3282_, 0, v_as_3276_);
return v___x_3282_;
}
else
{
lean_object* v_a_3283_; lean_object* v_type_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; 
v_a_3283_ = lean_array_fget_borrowed(v_as_3276_, v_i_3275_);
v_type_3284_ = lean_ctor_get(v_a_3283_, 2);
lean_inc_ref(v_type_3284_);
v___x_3285_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3273_, v___y_3277_, v_t_3274_, v_type_3284_);
lean_inc(v_a_3283_);
v___x_3286_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v_pu_3273_, v_a_3283_, v___x_3285_, v___y_3278_);
if (lean_ptr_tag(v___x_3286_) == 0)
{
lean_object* v_a_3287_; size_t v___x_3288_; size_t v___x_3289_; uint8_t v___x_3290_; 
v_a_3287_ = lean_ctor_get(v___x_3286_, 0);
lean_inc(v_a_3287_);
lean_dec_ref_known(v___x_3286_, 1);
v___x_3288_ = lean_ptr_addr(v_a_3283_);
v___x_3289_ = lean_ptr_addr(v_a_3287_);
v___x_3290_ = lean_usize_dec_eq(v___x_3288_, v___x_3289_);
if (v___x_3290_ == 0)
{
lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; 
v___x_3291_ = lean_unsigned_to_nat(1u);
v___x_3292_ = lean_nat_add(v_i_3275_, v___x_3291_);
v___x_3293_ = lean_array_fset(v_as_3276_, v_i_3275_, v_a_3287_);
lean_dec(v_i_3275_);
v_i_3275_ = v___x_3292_;
v_as_3276_ = v___x_3293_;
goto _start;
}
else
{
lean_object* v___x_3295_; lean_object* v___x_3296_; 
lean_dec(v_a_3287_);
v___x_3295_ = lean_unsigned_to_nat(1u);
v___x_3296_ = lean_nat_add(v_i_3275_, v___x_3295_);
lean_dec(v_i_3275_);
v_i_3275_ = v___x_3296_;
goto _start;
}
}
else
{
lean_object* v_a_3298_; lean_object* v___x_3300_; uint8_t v_isShared_3301_; uint8_t v_isSharedCheck_3305_; 
lean_dec_ref(v_as_3276_);
lean_dec(v_i_3275_);
v_a_3298_ = lean_ctor_get(v___x_3286_, 0);
v_isSharedCheck_3305_ = !lean_is_exclusive(v___x_3286_);
if (v_isSharedCheck_3305_ == 0)
{
v___x_3300_ = v___x_3286_;
v_isShared_3301_ = v_isSharedCheck_3305_;
goto v_resetjp_3299_;
}
else
{
lean_inc(v_a_3298_);
lean_dec(v___x_3286_);
v___x_3300_ = lean_box(0);
v_isShared_3301_ = v_isSharedCheck_3305_;
goto v_resetjp_3299_;
}
v_resetjp_3299_:
{
lean_object* v___x_3303_; 
if (v_isShared_3301_ == 0)
{
v___x_3303_ = v___x_3300_;
goto v_reusejp_3302_;
}
else
{
lean_object* v_reuseFailAlloc_3304_; 
v_reuseFailAlloc_3304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3304_, 0, v_a_3298_);
v___x_3303_ = v_reuseFailAlloc_3304_;
goto v_reusejp_3302_;
}
v_reusejp_3302_:
{
return v___x_3303_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg___boxed(lean_object* v_pu_3306_, lean_object* v_t_3307_, lean_object* v_i_3308_, lean_object* v_as_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_){
_start:
{
uint8_t v_pu_boxed_3313_; uint8_t v_t_boxed_3314_; lean_object* v_res_3315_; 
v_pu_boxed_3313_ = lean_unbox(v_pu_3306_);
v_t_boxed_3314_ = lean_unbox(v_t_3307_);
v_res_3315_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(v_pu_boxed_3313_, v_t_boxed_3314_, v_i_3308_, v_as_3309_, v___y_3310_, v___y_3311_);
lean_dec(v___y_3311_);
lean_dec_ref(v___y_3310_);
return v_res_3315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(uint8_t v_pu_3316_, uint8_t v_t_3317_, lean_object* v_ps_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_){
_start:
{
lean_object* v___x_3325_; lean_object* v___x_3326_; 
v___x_3325_ = lean_unsigned_to_nat(0u);
v___x_3326_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(v_pu_3316_, v_t_3317_, v___x_3325_, v_ps_3318_, v___y_3319_, v___y_3321_);
return v___x_3326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg___boxed(lean_object* v_pu_3327_, lean_object* v_t_3328_, lean_object* v_ps_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_){
_start:
{
uint8_t v_pu_boxed_3336_; uint8_t v_t_boxed_3337_; lean_object* v_res_3338_; 
v_pu_boxed_3336_ = lean_unbox(v_pu_3327_);
v_t_boxed_3337_ = lean_unbox(v_t_3328_);
v_res_3338_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_boxed_3336_, v_t_boxed_3337_, v_ps_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_, v___y_3334_);
lean_dec(v___y_3334_);
lean_dec_ref(v___y_3333_);
lean_dec(v___y_3332_);
lean_dec_ref(v___y_3331_);
lean_dec_ref(v___y_3330_);
return v_res_3338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(uint8_t v_pu_3339_, uint8_t v_t_3340_, lean_object* v_decl_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_){
_start:
{
lean_object* v_type_3345_; lean_object* v_value_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; 
v_type_3345_ = lean_ctor_get(v_decl_3341_, 2);
v_value_3346_ = lean_ctor_get(v_decl_3341_, 3);
lean_inc_ref(v_type_3345_);
v___x_3347_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3339_, v___y_3342_, v_t_3340_, v_type_3345_);
lean_inc(v_value_3346_);
v___x_3348_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normLetValueImp(v_pu_3339_, v___y_3342_, v_value_3346_, v_t_3340_);
v___x_3349_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v_pu_3339_, v_decl_3341_, v___x_3347_, v___x_3348_, v___y_3343_);
return v___x_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg___boxed(lean_object* v_pu_3350_, lean_object* v_t_3351_, lean_object* v_decl_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_){
_start:
{
uint8_t v_pu_boxed_3356_; uint8_t v_t_boxed_3357_; lean_object* v_res_3358_; 
v_pu_boxed_3356_ = lean_unbox(v_pu_3350_);
v_t_boxed_3357_ = lean_unbox(v_t_3351_);
v_res_3358_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(v_pu_boxed_3356_, v_t_boxed_3357_, v_decl_3352_, v___y_3353_, v___y_3354_);
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
return v_res_3358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(uint8_t v_pu_3359_, uint8_t v_t_3360_, lean_object* v_i_3361_, lean_object* v_as_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_){
_start:
{
lean_object* v___x_3369_; uint8_t v___x_3370_; 
v___x_3369_ = lean_array_get_size(v_as_3362_);
v___x_3370_ = lean_nat_dec_lt(v_i_3361_, v___x_3369_);
if (v___x_3370_ == 0)
{
lean_object* v___x_3371_; 
lean_dec(v_i_3361_);
v___x_3371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3371_, 0, v_as_3362_);
return v___x_3371_;
}
else
{
lean_object* v_a_3372_; lean_object* v_a_3374_; 
v_a_3372_ = lean_array_fget_borrowed(v_as_3362_, v_i_3361_);
switch(lean_obj_tag(v_a_3372_))
{
case 0:
{
lean_object* v_params_3385_; lean_object* v_code_3386_; lean_object* v___x_3387_; 
v_params_3385_ = lean_ctor_get(v_a_3372_, 1);
v_code_3386_ = lean_ctor_get(v_a_3372_, 2);
lean_inc_ref(v_params_3385_);
v___x_3387_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_3359_, v_t_3360_, v_params_3385_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_);
if (lean_ptr_tag(v___x_3387_) == 0)
{
lean_object* v_a_3388_; lean_object* v___x_3389_; 
v_a_3388_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_a_3388_);
lean_dec_ref_known(v___x_3387_, 1);
lean_inc_ref(v_code_3386_);
v___x_3389_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3359_, v_t_3360_, v_code_3386_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_);
if (lean_ptr_tag(v___x_3389_) == 0)
{
lean_object* v_a_3390_; lean_object* v___x_3391_; 
v_a_3390_ = lean_ctor_get(v___x_3389_, 0);
lean_inc(v_a_3390_);
lean_dec_ref_known(v___x_3389_, 1);
lean_inc_ref(v_a_3372_);
v___x_3391_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(v_pu_3359_, v_a_3372_, v_a_3388_, v_a_3390_);
v_a_3374_ = v___x_3391_;
goto v___jp_3373_;
}
else
{
lean_object* v_a_3392_; lean_object* v___x_3394_; uint8_t v_isShared_3395_; uint8_t v_isSharedCheck_3399_; 
lean_dec(v_a_3388_);
lean_dec_ref(v_as_3362_);
lean_dec(v_i_3361_);
v_a_3392_ = lean_ctor_get(v___x_3389_, 0);
v_isSharedCheck_3399_ = !lean_is_exclusive(v___x_3389_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3394_ = v___x_3389_;
v_isShared_3395_ = v_isSharedCheck_3399_;
goto v_resetjp_3393_;
}
else
{
lean_inc(v_a_3392_);
lean_dec(v___x_3389_);
v___x_3394_ = lean_box(0);
v_isShared_3395_ = v_isSharedCheck_3399_;
goto v_resetjp_3393_;
}
v_resetjp_3393_:
{
lean_object* v___x_3397_; 
if (v_isShared_3395_ == 0)
{
v___x_3397_ = v___x_3394_;
goto v_reusejp_3396_;
}
else
{
lean_object* v_reuseFailAlloc_3398_; 
v_reuseFailAlloc_3398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3398_, 0, v_a_3392_);
v___x_3397_ = v_reuseFailAlloc_3398_;
goto v_reusejp_3396_;
}
v_reusejp_3396_:
{
return v___x_3397_;
}
}
}
}
else
{
lean_object* v_a_3400_; lean_object* v___x_3402_; uint8_t v_isShared_3403_; uint8_t v_isSharedCheck_3407_; 
lean_dec_ref(v_as_3362_);
lean_dec(v_i_3361_);
v_a_3400_ = lean_ctor_get(v___x_3387_, 0);
v_isSharedCheck_3407_ = !lean_is_exclusive(v___x_3387_);
if (v_isSharedCheck_3407_ == 0)
{
v___x_3402_ = v___x_3387_;
v_isShared_3403_ = v_isSharedCheck_3407_;
goto v_resetjp_3401_;
}
else
{
lean_inc(v_a_3400_);
lean_dec(v___x_3387_);
v___x_3402_ = lean_box(0);
v_isShared_3403_ = v_isSharedCheck_3407_;
goto v_resetjp_3401_;
}
v_resetjp_3401_:
{
lean_object* v___x_3405_; 
if (v_isShared_3403_ == 0)
{
v___x_3405_ = v___x_3402_;
goto v_reusejp_3404_;
}
else
{
lean_object* v_reuseFailAlloc_3406_; 
v_reuseFailAlloc_3406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3406_, 0, v_a_3400_);
v___x_3405_ = v_reuseFailAlloc_3406_;
goto v_reusejp_3404_;
}
v_reusejp_3404_:
{
return v___x_3405_;
}
}
}
}
case 1:
{
lean_object* v_code_3408_; lean_object* v___x_3409_; 
v_code_3408_ = lean_ctor_get(v_a_3372_, 1);
lean_inc_ref(v_code_3408_);
v___x_3409_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3359_, v_t_3360_, v_code_3408_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_);
if (lean_ptr_tag(v___x_3409_) == 0)
{
lean_object* v_a_3410_; lean_object* v___x_3411_; 
v_a_3410_ = lean_ctor_get(v___x_3409_, 0);
lean_inc(v_a_3410_);
lean_dec_ref_known(v___x_3409_, 1);
lean_inc_ref(v_a_3372_);
v___x_3411_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_3372_, v_a_3410_);
v_a_3374_ = v___x_3411_;
goto v___jp_3373_;
}
else
{
lean_object* v_a_3412_; lean_object* v___x_3414_; uint8_t v_isShared_3415_; uint8_t v_isSharedCheck_3419_; 
lean_dec_ref(v_as_3362_);
lean_dec(v_i_3361_);
v_a_3412_ = lean_ctor_get(v___x_3409_, 0);
v_isSharedCheck_3419_ = !lean_is_exclusive(v___x_3409_);
if (v_isSharedCheck_3419_ == 0)
{
v___x_3414_ = v___x_3409_;
v_isShared_3415_ = v_isSharedCheck_3419_;
goto v_resetjp_3413_;
}
else
{
lean_inc(v_a_3412_);
lean_dec(v___x_3409_);
v___x_3414_ = lean_box(0);
v_isShared_3415_ = v_isSharedCheck_3419_;
goto v_resetjp_3413_;
}
v_resetjp_3413_:
{
lean_object* v___x_3417_; 
if (v_isShared_3415_ == 0)
{
v___x_3417_ = v___x_3414_;
goto v_reusejp_3416_;
}
else
{
lean_object* v_reuseFailAlloc_3418_; 
v_reuseFailAlloc_3418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3418_, 0, v_a_3412_);
v___x_3417_ = v_reuseFailAlloc_3418_;
goto v_reusejp_3416_;
}
v_reusejp_3416_:
{
return v___x_3417_;
}
}
}
}
case 2:
{
lean_object* v_code_3420_; lean_object* v___x_3421_; 
v_code_3420_ = lean_ctor_get(v_a_3372_, 0);
lean_inc_ref(v_code_3420_);
v___x_3421_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3359_, v_t_3360_, v_code_3420_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_);
if (lean_ptr_tag(v___x_3421_) == 0)
{
lean_object* v_a_3422_; lean_object* v___x_3423_; 
v_a_3422_ = lean_ctor_get(v___x_3421_, 0);
lean_inc(v_a_3422_);
lean_dec_ref_known(v___x_3421_, 1);
lean_inc_ref(v_a_3372_);
v___x_3423_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_3372_, v_a_3422_);
v_a_3374_ = v___x_3423_;
goto v___jp_3373_;
}
else
{
lean_object* v_a_3424_; lean_object* v___x_3426_; uint8_t v_isShared_3427_; uint8_t v_isSharedCheck_3431_; 
lean_dec_ref(v_as_3362_);
lean_dec(v_i_3361_);
v_a_3424_ = lean_ctor_get(v___x_3421_, 0);
v_isSharedCheck_3431_ = !lean_is_exclusive(v___x_3421_);
if (v_isSharedCheck_3431_ == 0)
{
v___x_3426_ = v___x_3421_;
v_isShared_3427_ = v_isSharedCheck_3431_;
goto v_resetjp_3425_;
}
else
{
lean_inc(v_a_3424_);
lean_dec(v___x_3421_);
v___x_3426_ = lean_box(0);
v_isShared_3427_ = v_isSharedCheck_3431_;
goto v_resetjp_3425_;
}
v_resetjp_3425_:
{
lean_object* v___x_3429_; 
if (v_isShared_3427_ == 0)
{
v___x_3429_ = v___x_3426_;
goto v_reusejp_3428_;
}
else
{
lean_object* v_reuseFailAlloc_3430_; 
v_reuseFailAlloc_3430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3430_, 0, v_a_3424_);
v___x_3429_ = v_reuseFailAlloc_3430_;
goto v_reusejp_3428_;
}
v_reusejp_3428_:
{
return v___x_3429_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3373_:
{
size_t v___x_3375_; size_t v___x_3376_; uint8_t v___x_3377_; 
v___x_3375_ = lean_ptr_addr(v_a_3372_);
v___x_3376_ = lean_ptr_addr(v_a_3374_);
v___x_3377_ = lean_usize_dec_eq(v___x_3375_, v___x_3376_);
if (v___x_3377_ == 0)
{
lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v___x_3378_ = lean_unsigned_to_nat(1u);
v___x_3379_ = lean_nat_add(v_i_3361_, v___x_3378_);
v___x_3380_ = lean_array_fset(v_as_3362_, v_i_3361_, v_a_3374_);
lean_dec(v_i_3361_);
v_i_3361_ = v___x_3379_;
v_as_3362_ = v___x_3380_;
goto _start;
}
else
{
lean_object* v___x_3382_; lean_object* v___x_3383_; 
lean_dec_ref(v_a_3374_);
v___x_3382_ = lean_unsigned_to_nat(1u);
v___x_3383_ = lean_nat_add(v_i_3361_, v___x_3382_);
lean_dec(v_i_3361_);
v_i_3361_ = v___x_3383_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCodeImp(uint8_t v_pu_3432_, uint8_t v_t_3433_, lean_object* v_code_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_, lean_object* v_a_3437_, lean_object* v_a_3438_, lean_object* v_a_3439_){
_start:
{
switch(lean_ptr_tag(v_code_3434_))
{
case 0:
{
lean_object* v_decl_3441_; lean_object* v_k_3442_; lean_object* v___x_3443_; 
v_decl_3441_ = lean_ctor_get(v_code_3434_, 0);
v_k_3442_ = lean_ctor_get(v_code_3434_, 1);
lean_inc_ref(v_decl_3441_);
v___x_3443_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(v_pu_3432_, v_t_3433_, v_decl_3441_, v_a_3435_, v_a_3437_);
if (lean_ptr_tag(v___x_3443_) == 0)
{
lean_object* v_a_3444_; lean_object* v___x_3445_; 
v_a_3444_ = lean_ctor_get(v___x_3443_, 0);
lean_inc(v_a_3444_);
lean_dec_ref_known(v___x_3443_, 1);
lean_inc_ref(v_k_3442_);
v___x_3445_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_3442_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_3445_) == 0)
{
lean_object* v_a_3446_; lean_object* v___x_3448_; uint8_t v_isShared_3449_; uint8_t v_isSharedCheck_3483_; 
v_a_3446_ = lean_ctor_get(v___x_3445_, 0);
v_isSharedCheck_3483_ = !lean_is_exclusive(v___x_3445_);
if (v_isSharedCheck_3483_ == 0)
{
v___x_3448_ = v___x_3445_;
v_isShared_3449_ = v_isSharedCheck_3483_;
goto v_resetjp_3447_;
}
else
{
lean_inc(v_a_3446_);
lean_dec(v___x_3445_);
v___x_3448_ = lean_box(0);
v_isShared_3449_ = v_isSharedCheck_3483_;
goto v_resetjp_3447_;
}
v_resetjp_3447_:
{
size_t v___x_3450_; size_t v___x_3451_; uint8_t v___x_3452_; 
v___x_3450_ = lean_ptr_addr(v_k_3442_);
v___x_3451_ = lean_ptr_addr(v_a_3446_);
v___x_3452_ = lean_usize_dec_eq(v___x_3450_, v___x_3451_);
if (v___x_3452_ == 0)
{
lean_object* v___x_3454_; uint8_t v_isShared_3455_; uint8_t v_isSharedCheck_3462_; 
v_isSharedCheck_3462_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3462_ == 0)
{
lean_object* v_unused_3463_; lean_object* v_unused_3464_; 
v_unused_3463_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3463_);
v_unused_3464_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3464_);
v___x_3454_ = v_code_3434_;
v_isShared_3455_ = v_isSharedCheck_3462_;
goto v_resetjp_3453_;
}
else
{
lean_dec(v_code_3434_);
v___x_3454_ = lean_box(0);
v_isShared_3455_ = v_isSharedCheck_3462_;
goto v_resetjp_3453_;
}
v_resetjp_3453_:
{
lean_object* v___x_3457_; 
if (v_isShared_3455_ == 0)
{
lean_ctor_set(v___x_3454_, 1, v_a_3446_);
lean_ctor_set(v___x_3454_, 0, v_a_3444_);
v___x_3457_ = v___x_3454_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3461_; 
v_reuseFailAlloc_3461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3461_, 0, v_a_3444_);
lean_ctor_set(v_reuseFailAlloc_3461_, 1, v_a_3446_);
v___x_3457_ = v_reuseFailAlloc_3461_;
goto v_reusejp_3456_;
}
v_reusejp_3456_:
{
lean_object* v___x_3459_; 
if (v_isShared_3449_ == 0)
{
lean_ctor_set(v___x_3448_, 0, v___x_3457_);
v___x_3459_ = v___x_3448_;
goto v_reusejp_3458_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v___x_3457_);
v___x_3459_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3458_;
}
v_reusejp_3458_:
{
return v___x_3459_;
}
}
}
}
else
{
size_t v___x_3465_; size_t v___x_3466_; uint8_t v___x_3467_; 
v___x_3465_ = lean_ptr_addr(v_decl_3441_);
v___x_3466_ = lean_ptr_addr(v_a_3444_);
v___x_3467_ = lean_usize_dec_eq(v___x_3465_, v___x_3466_);
if (v___x_3467_ == 0)
{
lean_object* v___x_3469_; uint8_t v_isShared_3470_; uint8_t v_isSharedCheck_3477_; 
v_isSharedCheck_3477_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3477_ == 0)
{
lean_object* v_unused_3478_; lean_object* v_unused_3479_; 
v_unused_3478_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3478_);
v_unused_3479_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3479_);
v___x_3469_ = v_code_3434_;
v_isShared_3470_ = v_isSharedCheck_3477_;
goto v_resetjp_3468_;
}
else
{
lean_dec(v_code_3434_);
v___x_3469_ = lean_box(0);
v_isShared_3470_ = v_isSharedCheck_3477_;
goto v_resetjp_3468_;
}
v_resetjp_3468_:
{
lean_object* v___x_3472_; 
if (v_isShared_3470_ == 0)
{
lean_ctor_set(v___x_3469_, 1, v_a_3446_);
lean_ctor_set(v___x_3469_, 0, v_a_3444_);
v___x_3472_ = v___x_3469_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3476_; 
v_reuseFailAlloc_3476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3476_, 0, v_a_3444_);
lean_ctor_set(v_reuseFailAlloc_3476_, 1, v_a_3446_);
v___x_3472_ = v_reuseFailAlloc_3476_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
lean_object* v___x_3474_; 
if (v_isShared_3449_ == 0)
{
lean_ctor_set(v___x_3448_, 0, v___x_3472_);
v___x_3474_ = v___x_3448_;
goto v_reusejp_3473_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v___x_3472_);
v___x_3474_ = v_reuseFailAlloc_3475_;
goto v_reusejp_3473_;
}
v_reusejp_3473_:
{
return v___x_3474_;
}
}
}
}
else
{
lean_object* v___x_3481_; 
lean_dec(v_a_3446_);
lean_dec(v_a_3444_);
if (v_isShared_3449_ == 0)
{
lean_ctor_set(v___x_3448_, 0, v_code_3434_);
v___x_3481_ = v___x_3448_;
goto v_reusejp_3480_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v_code_3434_);
v___x_3481_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3480_;
}
v_reusejp_3480_:
{
return v___x_3481_;
}
}
}
}
}
else
{
lean_dec(v_a_3444_);
lean_dec_ref_known(v_code_3434_, 2);
return v___x_3445_;
}
}
else
{
lean_object* v_a_3484_; lean_object* v___x_3486_; uint8_t v_isShared_3487_; uint8_t v_isSharedCheck_3491_; 
lean_dec_ref_known(v_code_3434_, 2);
v_a_3484_ = lean_ctor_get(v___x_3443_, 0);
v_isSharedCheck_3491_ = !lean_is_exclusive(v___x_3443_);
if (v_isSharedCheck_3491_ == 0)
{
v___x_3486_ = v___x_3443_;
v_isShared_3487_ = v_isSharedCheck_3491_;
goto v_resetjp_3485_;
}
else
{
lean_inc(v_a_3484_);
lean_dec(v___x_3443_);
v___x_3486_ = lean_box(0);
v_isShared_3487_ = v_isSharedCheck_3491_;
goto v_resetjp_3485_;
}
v_resetjp_3485_:
{
lean_object* v___x_3489_; 
if (v_isShared_3487_ == 0)
{
v___x_3489_ = v___x_3486_;
goto v_reusejp_3488_;
}
else
{
lean_object* v_reuseFailAlloc_3490_; 
v_reuseFailAlloc_3490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3490_, 0, v_a_3484_);
v___x_3489_ = v_reuseFailAlloc_3490_;
goto v_reusejp_3488_;
}
v_reusejp_3488_:
{
return v___x_3489_;
}
}
}
}
case 1:
{
lean_object* v_decl_3492_; lean_object* v_k_3493_; lean_object* v___x_3494_; 
v_decl_3492_ = lean_ctor_get(v_code_3434_, 0);
v_k_3493_ = lean_ctor_get(v_code_3434_, 1);
lean_inc_ref(v_decl_3492_);
v___x_3494_ = l_Lean_Compiler_LCNF_normFunDeclImp(v_pu_3432_, v_t_3433_, v_decl_3492_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_3494_) == 0)
{
lean_object* v_a_3495_; lean_object* v___x_3496_; 
v_a_3495_ = lean_ctor_get(v___x_3494_, 0);
lean_inc(v_a_3495_);
lean_dec_ref_known(v___x_3494_, 1);
lean_inc_ref(v_k_3493_);
v___x_3496_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_3493_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_3496_) == 0)
{
lean_object* v_a_3497_; lean_object* v___x_3499_; uint8_t v_isShared_3500_; uint8_t v_isSharedCheck_3534_; 
v_a_3497_ = lean_ctor_get(v___x_3496_, 0);
v_isSharedCheck_3534_ = !lean_is_exclusive(v___x_3496_);
if (v_isSharedCheck_3534_ == 0)
{
v___x_3499_ = v___x_3496_;
v_isShared_3500_ = v_isSharedCheck_3534_;
goto v_resetjp_3498_;
}
else
{
lean_inc(v_a_3497_);
lean_dec(v___x_3496_);
v___x_3499_ = lean_box(0);
v_isShared_3500_ = v_isSharedCheck_3534_;
goto v_resetjp_3498_;
}
v_resetjp_3498_:
{
size_t v___x_3501_; size_t v___x_3502_; uint8_t v___x_3503_; 
v___x_3501_ = lean_ptr_addr(v_k_3493_);
v___x_3502_ = lean_ptr_addr(v_a_3497_);
v___x_3503_ = lean_usize_dec_eq(v___x_3501_, v___x_3502_);
if (v___x_3503_ == 0)
{
lean_object* v___x_3505_; uint8_t v_isShared_3506_; uint8_t v_isSharedCheck_3513_; 
v_isSharedCheck_3513_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3513_ == 0)
{
lean_object* v_unused_3514_; lean_object* v_unused_3515_; 
v_unused_3514_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3514_);
v_unused_3515_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3515_);
v___x_3505_ = v_code_3434_;
v_isShared_3506_ = v_isSharedCheck_3513_;
goto v_resetjp_3504_;
}
else
{
lean_dec(v_code_3434_);
v___x_3505_ = lean_box(0);
v_isShared_3506_ = v_isSharedCheck_3513_;
goto v_resetjp_3504_;
}
v_resetjp_3504_:
{
lean_object* v___x_3508_; 
if (v_isShared_3506_ == 0)
{
lean_ctor_set(v___x_3505_, 1, v_a_3497_);
lean_ctor_set(v___x_3505_, 0, v_a_3495_);
v___x_3508_ = v___x_3505_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3512_; 
v_reuseFailAlloc_3512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3512_, 0, v_a_3495_);
lean_ctor_set(v_reuseFailAlloc_3512_, 1, v_a_3497_);
v___x_3508_ = v_reuseFailAlloc_3512_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
lean_object* v___x_3510_; 
if (v_isShared_3500_ == 0)
{
lean_ctor_set(v___x_3499_, 0, v___x_3508_);
v___x_3510_ = v___x_3499_;
goto v_reusejp_3509_;
}
else
{
lean_object* v_reuseFailAlloc_3511_; 
v_reuseFailAlloc_3511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3511_, 0, v___x_3508_);
v___x_3510_ = v_reuseFailAlloc_3511_;
goto v_reusejp_3509_;
}
v_reusejp_3509_:
{
return v___x_3510_;
}
}
}
}
else
{
size_t v___x_3516_; size_t v___x_3517_; uint8_t v___x_3518_; 
v___x_3516_ = lean_ptr_addr(v_decl_3492_);
v___x_3517_ = lean_ptr_addr(v_a_3495_);
v___x_3518_ = lean_usize_dec_eq(v___x_3516_, v___x_3517_);
if (v___x_3518_ == 0)
{
lean_object* v___x_3520_; uint8_t v_isShared_3521_; uint8_t v_isSharedCheck_3528_; 
v_isSharedCheck_3528_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3528_ == 0)
{
lean_object* v_unused_3529_; lean_object* v_unused_3530_; 
v_unused_3529_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3529_);
v_unused_3530_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3530_);
v___x_3520_ = v_code_3434_;
v_isShared_3521_ = v_isSharedCheck_3528_;
goto v_resetjp_3519_;
}
else
{
lean_dec(v_code_3434_);
v___x_3520_ = lean_box(0);
v_isShared_3521_ = v_isSharedCheck_3528_;
goto v_resetjp_3519_;
}
v_resetjp_3519_:
{
lean_object* v___x_3523_; 
if (v_isShared_3521_ == 0)
{
lean_ctor_set(v___x_3520_, 1, v_a_3497_);
lean_ctor_set(v___x_3520_, 0, v_a_3495_);
v___x_3523_ = v___x_3520_;
goto v_reusejp_3522_;
}
else
{
lean_object* v_reuseFailAlloc_3527_; 
v_reuseFailAlloc_3527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3527_, 0, v_a_3495_);
lean_ctor_set(v_reuseFailAlloc_3527_, 1, v_a_3497_);
v___x_3523_ = v_reuseFailAlloc_3527_;
goto v_reusejp_3522_;
}
v_reusejp_3522_:
{
lean_object* v___x_3525_; 
if (v_isShared_3500_ == 0)
{
lean_ctor_set(v___x_3499_, 0, v___x_3523_);
v___x_3525_ = v___x_3499_;
goto v_reusejp_3524_;
}
else
{
lean_object* v_reuseFailAlloc_3526_; 
v_reuseFailAlloc_3526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3526_, 0, v___x_3523_);
v___x_3525_ = v_reuseFailAlloc_3526_;
goto v_reusejp_3524_;
}
v_reusejp_3524_:
{
return v___x_3525_;
}
}
}
}
else
{
lean_object* v___x_3532_; 
lean_dec(v_a_3497_);
lean_dec(v_a_3495_);
if (v_isShared_3500_ == 0)
{
lean_ctor_set(v___x_3499_, 0, v_code_3434_);
v___x_3532_ = v___x_3499_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3533_; 
v_reuseFailAlloc_3533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3533_, 0, v_code_3434_);
v___x_3532_ = v_reuseFailAlloc_3533_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
return v___x_3532_;
}
}
}
}
}
else
{
lean_dec(v_a_3495_);
lean_dec_ref_known(v_code_3434_, 2);
return v___x_3496_;
}
}
else
{
lean_object* v_a_3535_; lean_object* v___x_3537_; uint8_t v_isShared_3538_; uint8_t v_isSharedCheck_3542_; 
lean_dec_ref_known(v_code_3434_, 2);
v_a_3535_ = lean_ctor_get(v___x_3494_, 0);
v_isSharedCheck_3542_ = !lean_is_exclusive(v___x_3494_);
if (v_isSharedCheck_3542_ == 0)
{
v___x_3537_ = v___x_3494_;
v_isShared_3538_ = v_isSharedCheck_3542_;
goto v_resetjp_3536_;
}
else
{
lean_inc(v_a_3535_);
lean_dec(v___x_3494_);
v___x_3537_ = lean_box(0);
v_isShared_3538_ = v_isSharedCheck_3542_;
goto v_resetjp_3536_;
}
v_resetjp_3536_:
{
lean_object* v___x_3540_; 
if (v_isShared_3538_ == 0)
{
v___x_3540_ = v___x_3537_;
goto v_reusejp_3539_;
}
else
{
lean_object* v_reuseFailAlloc_3541_; 
v_reuseFailAlloc_3541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3541_, 0, v_a_3535_);
v___x_3540_ = v_reuseFailAlloc_3541_;
goto v_reusejp_3539_;
}
v_reusejp_3539_:
{
return v___x_3540_;
}
}
}
}
case 2:
{
lean_object* v_decl_3543_; lean_object* v_k_3544_; lean_object* v___x_3545_; 
v_decl_3543_ = lean_ctor_get(v_code_3434_, 0);
v_k_3544_ = lean_ctor_get(v_code_3434_, 1);
lean_inc_ref(v_decl_3543_);
v___x_3545_ = l_Lean_Compiler_LCNF_normFunDeclImp(v_pu_3432_, v_t_3433_, v_decl_3543_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_3545_) == 0)
{
lean_object* v_a_3546_; lean_object* v___x_3547_; 
v_a_3546_ = lean_ctor_get(v___x_3545_, 0);
lean_inc(v_a_3546_);
lean_dec_ref_known(v___x_3545_, 1);
lean_inc_ref(v_k_3544_);
v___x_3547_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_3544_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_3547_) == 0)
{
lean_object* v_a_3548_; lean_object* v___x_3550_; uint8_t v_isShared_3551_; uint8_t v_isSharedCheck_3585_; 
v_a_3548_ = lean_ctor_get(v___x_3547_, 0);
v_isSharedCheck_3585_ = !lean_is_exclusive(v___x_3547_);
if (v_isSharedCheck_3585_ == 0)
{
v___x_3550_ = v___x_3547_;
v_isShared_3551_ = v_isSharedCheck_3585_;
goto v_resetjp_3549_;
}
else
{
lean_inc(v_a_3548_);
lean_dec(v___x_3547_);
v___x_3550_ = lean_box(0);
v_isShared_3551_ = v_isSharedCheck_3585_;
goto v_resetjp_3549_;
}
v_resetjp_3549_:
{
size_t v___x_3552_; size_t v___x_3553_; uint8_t v___x_3554_; 
v___x_3552_ = lean_ptr_addr(v_k_3544_);
v___x_3553_ = lean_ptr_addr(v_a_3548_);
v___x_3554_ = lean_usize_dec_eq(v___x_3552_, v___x_3553_);
if (v___x_3554_ == 0)
{
lean_object* v___x_3556_; uint8_t v_isShared_3557_; uint8_t v_isSharedCheck_3564_; 
v_isSharedCheck_3564_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3564_ == 0)
{
lean_object* v_unused_3565_; lean_object* v_unused_3566_; 
v_unused_3565_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3565_);
v_unused_3566_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3566_);
v___x_3556_ = v_code_3434_;
v_isShared_3557_ = v_isSharedCheck_3564_;
goto v_resetjp_3555_;
}
else
{
lean_dec(v_code_3434_);
v___x_3556_ = lean_box(0);
v_isShared_3557_ = v_isSharedCheck_3564_;
goto v_resetjp_3555_;
}
v_resetjp_3555_:
{
lean_object* v___x_3559_; 
if (v_isShared_3557_ == 0)
{
lean_ctor_set(v___x_3556_, 1, v_a_3548_);
lean_ctor_set(v___x_3556_, 0, v_a_3546_);
v___x_3559_ = v___x_3556_;
goto v_reusejp_3558_;
}
else
{
lean_object* v_reuseFailAlloc_3563_; 
v_reuseFailAlloc_3563_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3563_, 0, v_a_3546_);
lean_ctor_set(v_reuseFailAlloc_3563_, 1, v_a_3548_);
v___x_3559_ = v_reuseFailAlloc_3563_;
goto v_reusejp_3558_;
}
v_reusejp_3558_:
{
lean_object* v___x_3561_; 
if (v_isShared_3551_ == 0)
{
lean_ctor_set(v___x_3550_, 0, v___x_3559_);
v___x_3561_ = v___x_3550_;
goto v_reusejp_3560_;
}
else
{
lean_object* v_reuseFailAlloc_3562_; 
v_reuseFailAlloc_3562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3562_, 0, v___x_3559_);
v___x_3561_ = v_reuseFailAlloc_3562_;
goto v_reusejp_3560_;
}
v_reusejp_3560_:
{
return v___x_3561_;
}
}
}
}
else
{
size_t v___x_3567_; size_t v___x_3568_; uint8_t v___x_3569_; 
v___x_3567_ = lean_ptr_addr(v_decl_3543_);
v___x_3568_ = lean_ptr_addr(v_a_3546_);
v___x_3569_ = lean_usize_dec_eq(v___x_3567_, v___x_3568_);
if (v___x_3569_ == 0)
{
lean_object* v___x_3571_; uint8_t v_isShared_3572_; uint8_t v_isSharedCheck_3579_; 
v_isSharedCheck_3579_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3579_ == 0)
{
lean_object* v_unused_3580_; lean_object* v_unused_3581_; 
v_unused_3580_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3580_);
v_unused_3581_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3581_);
v___x_3571_ = v_code_3434_;
v_isShared_3572_ = v_isSharedCheck_3579_;
goto v_resetjp_3570_;
}
else
{
lean_dec(v_code_3434_);
v___x_3571_ = lean_box(0);
v_isShared_3572_ = v_isSharedCheck_3579_;
goto v_resetjp_3570_;
}
v_resetjp_3570_:
{
lean_object* v___x_3574_; 
if (v_isShared_3572_ == 0)
{
lean_ctor_set(v___x_3571_, 1, v_a_3548_);
lean_ctor_set(v___x_3571_, 0, v_a_3546_);
v___x_3574_ = v___x_3571_;
goto v_reusejp_3573_;
}
else
{
lean_object* v_reuseFailAlloc_3578_; 
v_reuseFailAlloc_3578_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3578_, 0, v_a_3546_);
lean_ctor_set(v_reuseFailAlloc_3578_, 1, v_a_3548_);
v___x_3574_ = v_reuseFailAlloc_3578_;
goto v_reusejp_3573_;
}
v_reusejp_3573_:
{
lean_object* v___x_3576_; 
if (v_isShared_3551_ == 0)
{
lean_ctor_set(v___x_3550_, 0, v___x_3574_);
v___x_3576_ = v___x_3550_;
goto v_reusejp_3575_;
}
else
{
lean_object* v_reuseFailAlloc_3577_; 
v_reuseFailAlloc_3577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3577_, 0, v___x_3574_);
v___x_3576_ = v_reuseFailAlloc_3577_;
goto v_reusejp_3575_;
}
v_reusejp_3575_:
{
return v___x_3576_;
}
}
}
}
else
{
lean_object* v___x_3583_; 
lean_dec(v_a_3548_);
lean_dec(v_a_3546_);
if (v_isShared_3551_ == 0)
{
lean_ctor_set(v___x_3550_, 0, v_code_3434_);
v___x_3583_ = v___x_3550_;
goto v_reusejp_3582_;
}
else
{
lean_object* v_reuseFailAlloc_3584_; 
v_reuseFailAlloc_3584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3584_, 0, v_code_3434_);
v___x_3583_ = v_reuseFailAlloc_3584_;
goto v_reusejp_3582_;
}
v_reusejp_3582_:
{
return v___x_3583_;
}
}
}
}
}
else
{
lean_dec(v_a_3546_);
lean_dec_ref_known(v_code_3434_, 2);
return v___x_3547_;
}
}
else
{
lean_object* v_a_3586_; lean_object* v___x_3588_; uint8_t v_isShared_3589_; uint8_t v_isSharedCheck_3593_; 
lean_dec_ref_known(v_code_3434_, 2);
v_a_3586_ = lean_ctor_get(v___x_3545_, 0);
v_isSharedCheck_3593_ = !lean_is_exclusive(v___x_3545_);
if (v_isSharedCheck_3593_ == 0)
{
v___x_3588_ = v___x_3545_;
v_isShared_3589_ = v_isSharedCheck_3593_;
goto v_resetjp_3587_;
}
else
{
lean_inc(v_a_3586_);
lean_dec(v___x_3545_);
v___x_3588_ = lean_box(0);
v_isShared_3589_ = v_isSharedCheck_3593_;
goto v_resetjp_3587_;
}
v_resetjp_3587_:
{
lean_object* v___x_3591_; 
if (v_isShared_3589_ == 0)
{
v___x_3591_ = v___x_3588_;
goto v_reusejp_3590_;
}
else
{
lean_object* v_reuseFailAlloc_3592_; 
v_reuseFailAlloc_3592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3592_, 0, v_a_3586_);
v___x_3591_ = v_reuseFailAlloc_3592_;
goto v_reusejp_3590_;
}
v_reusejp_3590_:
{
return v___x_3591_;
}
}
}
}
case 3:
{
lean_object* v_fvarId_3594_; lean_object* v_args_3595_; lean_object* v___x_3596_; 
v_fvarId_3594_ = lean_ctor_get(v_code_3434_, 0);
v_args_3595_ = lean_ctor_get(v_code_3434_, 1);
lean_inc(v_fvarId_3594_);
v___x_3596_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_fvarId_3594_, v_t_3433_);
if (!lean_is_scalar(v___x_3596_))
{
lean_object* v_fvarId_3597_; lean_object* v___x_3598_; 
v_fvarId_3597_ = lean_ctor_get(v___x_3596_, 0);
lean_inc(v_fvarId_3597_);
lean_dec_ref_known(v___x_3596_, 1);
lean_inc_ref(v_args_3595_);
v___x_3598_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_3432_, v_t_3433_, v_args_3595_, v_a_3435_);
if (lean_ptr_tag(v___x_3598_) == 0)
{
lean_object* v_a_3599_; lean_object* v___x_3601_; uint8_t v_isShared_3602_; uint8_t v_isSharedCheck_3634_; 
v_a_3599_ = lean_ctor_get(v___x_3598_, 0);
v_isSharedCheck_3634_ = !lean_is_exclusive(v___x_3598_);
if (v_isSharedCheck_3634_ == 0)
{
v___x_3601_ = v___x_3598_;
v_isShared_3602_ = v_isSharedCheck_3634_;
goto v_resetjp_3600_;
}
else
{
lean_inc(v_a_3599_);
lean_dec(v___x_3598_);
v___x_3601_ = lean_box(0);
v_isShared_3602_ = v_isSharedCheck_3634_;
goto v_resetjp_3600_;
}
v_resetjp_3600_:
{
uint8_t v___x_3603_; 
v___x_3603_ = l_Lean_instBEqFVarId_beq(v_fvarId_3594_, v_fvarId_3597_);
if (v___x_3603_ == 0)
{
lean_object* v___x_3605_; uint8_t v_isShared_3606_; uint8_t v_isSharedCheck_3613_; 
v_isSharedCheck_3613_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3613_ == 0)
{
lean_object* v_unused_3614_; lean_object* v_unused_3615_; 
v_unused_3614_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3614_);
v_unused_3615_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3615_);
v___x_3605_ = v_code_3434_;
v_isShared_3606_ = v_isSharedCheck_3613_;
goto v_resetjp_3604_;
}
else
{
lean_dec(v_code_3434_);
v___x_3605_ = lean_box(0);
v_isShared_3606_ = v_isSharedCheck_3613_;
goto v_resetjp_3604_;
}
v_resetjp_3604_:
{
lean_object* v___x_3608_; 
if (v_isShared_3606_ == 0)
{
lean_ctor_set(v___x_3605_, 1, v_a_3599_);
lean_ctor_set(v___x_3605_, 0, v_fvarId_3597_);
v___x_3608_ = v___x_3605_;
goto v_reusejp_3607_;
}
else
{
lean_object* v_reuseFailAlloc_3612_; 
v_reuseFailAlloc_3612_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3612_, 0, v_fvarId_3597_);
lean_ctor_set(v_reuseFailAlloc_3612_, 1, v_a_3599_);
v___x_3608_ = v_reuseFailAlloc_3612_;
goto v_reusejp_3607_;
}
v_reusejp_3607_:
{
lean_object* v___x_3610_; 
if (v_isShared_3602_ == 0)
{
lean_ctor_set(v___x_3601_, 0, v___x_3608_);
v___x_3610_ = v___x_3601_;
goto v_reusejp_3609_;
}
else
{
lean_object* v_reuseFailAlloc_3611_; 
v_reuseFailAlloc_3611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3611_, 0, v___x_3608_);
v___x_3610_ = v_reuseFailAlloc_3611_;
goto v_reusejp_3609_;
}
v_reusejp_3609_:
{
return v___x_3610_;
}
}
}
}
else
{
size_t v___x_3616_; size_t v___x_3617_; uint8_t v___x_3618_; 
v___x_3616_ = lean_ptr_addr(v_args_3595_);
v___x_3617_ = lean_ptr_addr(v_a_3599_);
v___x_3618_ = lean_usize_dec_eq(v___x_3616_, v___x_3617_);
if (v___x_3618_ == 0)
{
lean_object* v___x_3620_; uint8_t v_isShared_3621_; uint8_t v_isSharedCheck_3628_; 
v_isSharedCheck_3628_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3628_ == 0)
{
lean_object* v_unused_3629_; lean_object* v_unused_3630_; 
v_unused_3629_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3629_);
v_unused_3630_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3630_);
v___x_3620_ = v_code_3434_;
v_isShared_3621_ = v_isSharedCheck_3628_;
goto v_resetjp_3619_;
}
else
{
lean_dec(v_code_3434_);
v___x_3620_ = lean_box(0);
v_isShared_3621_ = v_isSharedCheck_3628_;
goto v_resetjp_3619_;
}
v_resetjp_3619_:
{
lean_object* v___x_3623_; 
if (v_isShared_3621_ == 0)
{
lean_ctor_set(v___x_3620_, 1, v_a_3599_);
lean_ctor_set(v___x_3620_, 0, v_fvarId_3597_);
v___x_3623_ = v___x_3620_;
goto v_reusejp_3622_;
}
else
{
lean_object* v_reuseFailAlloc_3627_; 
v_reuseFailAlloc_3627_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3627_, 0, v_fvarId_3597_);
lean_ctor_set(v_reuseFailAlloc_3627_, 1, v_a_3599_);
v___x_3623_ = v_reuseFailAlloc_3627_;
goto v_reusejp_3622_;
}
v_reusejp_3622_:
{
lean_object* v___x_3625_; 
if (v_isShared_3602_ == 0)
{
lean_ctor_set(v___x_3601_, 0, v___x_3623_);
v___x_3625_ = v___x_3601_;
goto v_reusejp_3624_;
}
else
{
lean_object* v_reuseFailAlloc_3626_; 
v_reuseFailAlloc_3626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3626_, 0, v___x_3623_);
v___x_3625_ = v_reuseFailAlloc_3626_;
goto v_reusejp_3624_;
}
v_reusejp_3624_:
{
return v___x_3625_;
}
}
}
}
else
{
lean_object* v___x_3632_; 
lean_dec(v_a_3599_);
lean_dec(v_fvarId_3597_);
if (v_isShared_3602_ == 0)
{
lean_ctor_set(v___x_3601_, 0, v_code_3434_);
v___x_3632_ = v___x_3601_;
goto v_reusejp_3631_;
}
else
{
lean_object* v_reuseFailAlloc_3633_; 
v_reuseFailAlloc_3633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3633_, 0, v_code_3434_);
v___x_3632_ = v_reuseFailAlloc_3633_;
goto v_reusejp_3631_;
}
v_reusejp_3631_:
{
return v___x_3632_;
}
}
}
}
}
else
{
lean_object* v_a_3635_; lean_object* v___x_3637_; uint8_t v_isShared_3638_; uint8_t v_isSharedCheck_3642_; 
lean_dec(v_fvarId_3597_);
lean_dec_ref_known(v_code_3434_, 2);
v_a_3635_ = lean_ctor_get(v___x_3598_, 0);
v_isSharedCheck_3642_ = !lean_is_exclusive(v___x_3598_);
if (v_isSharedCheck_3642_ == 0)
{
v___x_3637_ = v___x_3598_;
v_isShared_3638_ = v_isSharedCheck_3642_;
goto v_resetjp_3636_;
}
else
{
lean_inc(v_a_3635_);
lean_dec(v___x_3598_);
v___x_3637_ = lean_box(0);
v_isShared_3638_ = v_isSharedCheck_3642_;
goto v_resetjp_3636_;
}
v_resetjp_3636_:
{
lean_object* v___x_3640_; 
if (v_isShared_3638_ == 0)
{
v___x_3640_ = v___x_3637_;
goto v_reusejp_3639_;
}
else
{
lean_object* v_reuseFailAlloc_3641_; 
v_reuseFailAlloc_3641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3641_, 0, v_a_3635_);
v___x_3640_ = v_reuseFailAlloc_3641_;
goto v_reusejp_3639_;
}
v_reusejp_3639_:
{
return v___x_3640_;
}
}
}
}
else
{
lean_object* v___x_3643_; 
lean_dec_ref_known(v_code_3434_, 2);
v___x_3643_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_3643_;
}
}
case 4:
{
lean_object* v_cases_3644_; lean_object* v_typeName_3645_; lean_object* v_resultType_3646_; lean_object* v_discr_3647_; lean_object* v_alts_3648_; lean_object* v___x_3650_; uint8_t v_isShared_3651_; uint8_t v_isSharedCheck_3693_; 
v_cases_3644_ = lean_ctor_get(v_code_3434_, 0);
lean_inc_ref(v_cases_3644_);
v_typeName_3645_ = lean_ctor_get(v_cases_3644_, 0);
v_resultType_3646_ = lean_ctor_get(v_cases_3644_, 1);
v_discr_3647_ = lean_ctor_get(v_cases_3644_, 2);
v_alts_3648_ = lean_ctor_get(v_cases_3644_, 3);
v_isSharedCheck_3693_ = !lean_is_exclusive(v_cases_3644_);
if (v_isSharedCheck_3693_ == 0)
{
v___x_3650_ = v_cases_3644_;
v_isShared_3651_ = v_isSharedCheck_3693_;
goto v_resetjp_3649_;
}
else
{
lean_inc(v_alts_3648_);
lean_inc(v_discr_3647_);
lean_inc(v_resultType_3646_);
lean_inc(v_typeName_3645_);
lean_dec(v_cases_3644_);
v___x_3650_ = lean_box(0);
v_isShared_3651_ = v_isSharedCheck_3693_;
goto v_resetjp_3649_;
}
v_resetjp_3649_:
{
lean_object* v___x_3652_; lean_object* v___x_3653_; 
lean_inc_ref(v_resultType_3646_);
v___x_3652_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3432_, v_a_3435_, v_t_3433_, v_resultType_3646_);
lean_inc(v_discr_3647_);
v___x_3653_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_discr_3647_, v_t_3433_);
if (!lean_is_scalar(v___x_3653_))
{
lean_object* v_fvarId_3654_; lean_object* v___x_3656_; uint8_t v_isShared_3657_; uint8_t v_isSharedCheck_3691_; 
v_fvarId_3654_ = lean_ctor_get(v___x_3653_, 0);
v_isSharedCheck_3691_ = !lean_is_exclusive(v___x_3653_);
if (v_isSharedCheck_3691_ == 0)
{
v___x_3656_ = v___x_3653_;
v_isShared_3657_ = v_isSharedCheck_3691_;
goto v_resetjp_3655_;
}
else
{
lean_inc(v_fvarId_3654_);
lean_dec(v___x_3653_);
v___x_3656_ = lean_box(0);
v_isShared_3657_ = v_isSharedCheck_3691_;
goto v_resetjp_3655_;
}
v_resetjp_3655_:
{
lean_object* v___x_3658_; lean_object* v___x_3659_; 
v___x_3658_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_3648_);
v___x_3659_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(v_pu_3432_, v_t_3433_, v___x_3658_, v_alts_3648_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_3659_) == 0)
{
lean_object* v_a_3660_; lean_object* v___x_3662_; uint8_t v_isShared_3663_; uint8_t v_isSharedCheck_3682_; 
v_a_3660_ = lean_ctor_get(v___x_3659_, 0);
v_isSharedCheck_3682_ = !lean_is_exclusive(v___x_3659_);
if (v_isSharedCheck_3682_ == 0)
{
v___x_3662_ = v___x_3659_;
v_isShared_3663_ = v_isSharedCheck_3682_;
goto v_resetjp_3661_;
}
else
{
lean_inc(v_a_3660_);
lean_dec(v___x_3659_);
v___x_3662_ = lean_box(0);
v_isShared_3663_ = v_isSharedCheck_3682_;
goto v_resetjp_3661_;
}
v_resetjp_3661_:
{
size_t v___x_3674_; size_t v___x_3675_; uint8_t v___x_3676_; 
v___x_3674_ = lean_ptr_addr(v_alts_3648_);
lean_dec_ref(v_alts_3648_);
v___x_3675_ = lean_ptr_addr(v_a_3660_);
v___x_3676_ = lean_usize_dec_eq(v___x_3674_, v___x_3675_);
if (v___x_3676_ == 0)
{
lean_dec(v_discr_3647_);
lean_dec_ref(v_resultType_3646_);
lean_dec_ref_known(v_code_3434_, 1);
goto v___jp_3664_;
}
else
{
size_t v___x_3677_; size_t v___x_3678_; uint8_t v___x_3679_; 
v___x_3677_ = lean_ptr_addr(v_resultType_3646_);
lean_dec_ref(v_resultType_3646_);
v___x_3678_ = lean_ptr_addr(v___x_3652_);
v___x_3679_ = lean_usize_dec_eq(v___x_3677_, v___x_3678_);
if (v___x_3679_ == 0)
{
lean_dec(v_discr_3647_);
lean_dec_ref_known(v_code_3434_, 1);
goto v___jp_3664_;
}
else
{
uint8_t v___x_3680_; 
v___x_3680_ = l_Lean_instBEqFVarId_beq(v_discr_3647_, v_fvarId_3654_);
lean_dec(v_discr_3647_);
if (v___x_3680_ == 0)
{
lean_dec_ref_known(v_code_3434_, 1);
goto v___jp_3664_;
}
else
{
lean_object* v___x_3681_; 
lean_del_object(v___x_3662_);
lean_dec(v_a_3660_);
lean_del_object(v___x_3656_);
lean_dec(v_fvarId_3654_);
lean_dec_ref(v___x_3652_);
lean_del_object(v___x_3650_);
lean_dec(v_typeName_3645_);
v___x_3681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3681_, 0, v_code_3434_);
return v___x_3681_;
}
}
}
v___jp_3664_:
{
lean_object* v___x_3666_; 
if (v_isShared_3651_ == 0)
{
lean_ctor_set(v___x_3650_, 3, v_a_3660_);
lean_ctor_set(v___x_3650_, 2, v_fvarId_3654_);
lean_ctor_set(v___x_3650_, 1, v___x_3652_);
v___x_3666_ = v___x_3650_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3673_; 
v_reuseFailAlloc_3673_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3673_, 0, v_typeName_3645_);
lean_ctor_set(v_reuseFailAlloc_3673_, 1, v___x_3652_);
lean_ctor_set(v_reuseFailAlloc_3673_, 2, v_fvarId_3654_);
lean_ctor_set(v_reuseFailAlloc_3673_, 3, v_a_3660_);
v___x_3666_ = v_reuseFailAlloc_3673_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
lean_object* v___x_3668_; 
if (v_isShared_3657_ == 0)
{
lean_ctor_set_tag(v___x_3656_, 4);
lean_ctor_set(v___x_3656_, 0, v___x_3666_);
v___x_3668_ = v___x_3656_;
goto v_reusejp_3667_;
}
else
{
lean_object* v_reuseFailAlloc_3672_; 
v_reuseFailAlloc_3672_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3672_, 0, v___x_3666_);
v___x_3668_ = v_reuseFailAlloc_3672_;
goto v_reusejp_3667_;
}
v_reusejp_3667_:
{
lean_object* v___x_3670_; 
if (v_isShared_3663_ == 0)
{
lean_ctor_set(v___x_3662_, 0, v___x_3668_);
v___x_3670_ = v___x_3662_;
goto v_reusejp_3669_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v___x_3668_);
v___x_3670_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3669_;
}
v_reusejp_3669_:
{
return v___x_3670_;
}
}
}
}
}
}
else
{
lean_object* v_a_3683_; lean_object* v___x_3685_; uint8_t v_isShared_3686_; uint8_t v_isSharedCheck_3690_; 
lean_del_object(v___x_3656_);
lean_dec(v_fvarId_3654_);
lean_dec_ref(v___x_3652_);
lean_del_object(v___x_3650_);
lean_dec_ref(v_alts_3648_);
lean_dec(v_discr_3647_);
lean_dec_ref(v_resultType_3646_);
lean_dec(v_typeName_3645_);
lean_dec_ref_known(v_code_3434_, 1);
v_a_3683_ = lean_ctor_get(v___x_3659_, 0);
v_isSharedCheck_3690_ = !lean_is_exclusive(v___x_3659_);
if (v_isSharedCheck_3690_ == 0)
{
v___x_3685_ = v___x_3659_;
v_isShared_3686_ = v_isSharedCheck_3690_;
goto v_resetjp_3684_;
}
else
{
lean_inc(v_a_3683_);
lean_dec(v___x_3659_);
v___x_3685_ = lean_box(0);
v_isShared_3686_ = v_isSharedCheck_3690_;
goto v_resetjp_3684_;
}
v_resetjp_3684_:
{
lean_object* v___x_3688_; 
if (v_isShared_3686_ == 0)
{
v___x_3688_ = v___x_3685_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3689_; 
v_reuseFailAlloc_3689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3689_, 0, v_a_3683_);
v___x_3688_ = v_reuseFailAlloc_3689_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
return v___x_3688_;
}
}
}
}
}
else
{
lean_object* v___x_3692_; 
lean_dec_ref(v___x_3652_);
lean_del_object(v___x_3650_);
lean_dec_ref(v_alts_3648_);
lean_dec(v_discr_3647_);
lean_dec_ref(v_resultType_3646_);
lean_dec(v_typeName_3645_);
lean_dec_ref_known(v_code_3434_, 1);
v___x_3692_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_3692_;
}
}
}
case 5:
{
lean_object* v_fvarId_3694_; lean_object* v___x_3695_; 
v_fvarId_3694_ = lean_ctor_get(v_code_3434_, 0);
lean_inc(v_fvarId_3694_);
v___x_3695_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_fvarId_3694_, v_t_3433_);
if (!lean_is_scalar(v___x_3695_))
{
lean_object* v_fvarId_3696_; lean_object* v___x_3698_; uint8_t v_isShared_3699_; uint8_t v_isSharedCheck_3715_; 
v_fvarId_3696_ = lean_ctor_get(v___x_3695_, 0);
v_isSharedCheck_3715_ = !lean_is_exclusive(v___x_3695_);
if (v_isSharedCheck_3715_ == 0)
{
v___x_3698_ = v___x_3695_;
v_isShared_3699_ = v_isSharedCheck_3715_;
goto v_resetjp_3697_;
}
else
{
lean_inc(v_fvarId_3696_);
lean_dec(v___x_3695_);
v___x_3698_ = lean_box(0);
v_isShared_3699_ = v_isSharedCheck_3715_;
goto v_resetjp_3697_;
}
v_resetjp_3697_:
{
uint8_t v___x_3700_; 
v___x_3700_ = l_Lean_instBEqFVarId_beq(v_fvarId_3694_, v_fvarId_3696_);
if (v___x_3700_ == 0)
{
lean_object* v___x_3702_; uint8_t v_isShared_3703_; uint8_t v_isSharedCheck_3710_; 
v_isSharedCheck_3710_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3710_ == 0)
{
lean_object* v_unused_3711_; 
v_unused_3711_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3711_);
v___x_3702_ = v_code_3434_;
v_isShared_3703_ = v_isSharedCheck_3710_;
goto v_resetjp_3701_;
}
else
{
lean_dec(v_code_3434_);
v___x_3702_ = lean_box(0);
v_isShared_3703_ = v_isSharedCheck_3710_;
goto v_resetjp_3701_;
}
v_resetjp_3701_:
{
lean_object* v___x_3705_; 
if (v_isShared_3703_ == 0)
{
lean_ctor_set(v___x_3702_, 0, v_fvarId_3696_);
v___x_3705_ = v___x_3702_;
goto v_reusejp_3704_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v_fvarId_3696_);
v___x_3705_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3704_;
}
v_reusejp_3704_:
{
lean_object* v___x_3707_; 
if (v_isShared_3699_ == 0)
{
lean_ctor_set(v___x_3698_, 0, v___x_3705_);
v___x_3707_ = v___x_3698_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3708_; 
v_reuseFailAlloc_3708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3708_, 0, v___x_3705_);
v___x_3707_ = v_reuseFailAlloc_3708_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
return v___x_3707_;
}
}
}
}
else
{
lean_object* v___x_3713_; 
lean_dec(v_fvarId_3696_);
if (v_isShared_3699_ == 0)
{
lean_ctor_set(v___x_3698_, 0, v_code_3434_);
v___x_3713_ = v___x_3698_;
goto v_reusejp_3712_;
}
else
{
lean_object* v_reuseFailAlloc_3714_; 
v_reuseFailAlloc_3714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3714_, 0, v_code_3434_);
v___x_3713_ = v_reuseFailAlloc_3714_;
goto v_reusejp_3712_;
}
v_reusejp_3712_:
{
return v___x_3713_;
}
}
}
}
else
{
lean_object* v___x_3716_; 
lean_dec_ref_known(v_code_3434_, 1);
v___x_3716_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_3716_;
}
}
case 6:
{
lean_object* v_type_3717_; lean_object* v___x_3718_; size_t v___x_3719_; size_t v___x_3720_; uint8_t v___x_3721_; 
v_type_3717_ = lean_ctor_get(v_code_3434_, 0);
lean_inc_ref(v_type_3717_);
v___x_3718_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3432_, v_a_3435_, v_t_3433_, v_type_3717_);
v___x_3719_ = lean_ptr_addr(v_type_3717_);
v___x_3720_ = lean_ptr_addr(v___x_3718_);
v___x_3721_ = lean_usize_dec_eq(v___x_3719_, v___x_3720_);
if (v___x_3721_ == 0)
{
lean_object* v___x_3723_; uint8_t v_isShared_3724_; uint8_t v_isSharedCheck_3729_; 
v_isSharedCheck_3729_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3729_ == 0)
{
lean_object* v_unused_3730_; 
v_unused_3730_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3730_);
v___x_3723_ = v_code_3434_;
v_isShared_3724_ = v_isSharedCheck_3729_;
goto v_resetjp_3722_;
}
else
{
lean_dec(v_code_3434_);
v___x_3723_ = lean_box(0);
v_isShared_3724_ = v_isSharedCheck_3729_;
goto v_resetjp_3722_;
}
v_resetjp_3722_:
{
lean_object* v___x_3726_; 
if (v_isShared_3724_ == 0)
{
lean_ctor_set(v___x_3723_, 0, v___x_3718_);
v___x_3726_ = v___x_3723_;
goto v_reusejp_3725_;
}
else
{
lean_object* v_reuseFailAlloc_3728_; 
v_reuseFailAlloc_3728_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3728_, 0, v___x_3718_);
v___x_3726_ = v_reuseFailAlloc_3728_;
goto v_reusejp_3725_;
}
v_reusejp_3725_:
{
lean_object* v___x_3727_; 
v___x_3727_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3727_, 0, v___x_3726_);
return v___x_3727_;
}
}
}
else
{
lean_object* v___x_3731_; 
lean_dec_ref(v___x_3718_);
v___x_3731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3731_, 0, v_code_3434_);
return v___x_3731_;
}
}
case 7:
{
lean_object* v_fvarId_3732_; lean_object* v_i_3733_; lean_object* v_y_3734_; lean_object* v_k_3735_; lean_object* v___x_3736_; 
v_fvarId_3732_ = lean_ctor_get(v_code_3434_, 0);
v_i_3733_ = lean_ctor_get(v_code_3434_, 1);
v_y_3734_ = lean_ctor_get(v_code_3434_, 2);
v_k_3735_ = lean_ctor_get(v_code_3434_, 3);
lean_inc(v_fvarId_3732_);
v___x_3736_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_fvarId_3732_, v_t_3433_);
if (!lean_is_scalar(v___x_3736_))
{
lean_object* v_fvarId_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; 
v_fvarId_3737_ = lean_ctor_get(v___x_3736_, 0);
lean_inc(v_fvarId_3737_);
lean_dec_ref_known(v___x_3736_, 1);
lean_inc(v_y_3734_);
v___x_3738_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normArgImp(v_pu_3432_, v_a_3435_, v_y_3734_, v_t_3433_);
lean_inc_ref(v_k_3735_);
v___x_3739_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_3735_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_3739_) == 0)
{
lean_object* v_a_3740_; lean_object* v___x_3742_; uint8_t v_isShared_3743_; uint8_t v_isSharedCheck_3813_; 
v_a_3740_ = lean_ctor_get(v___x_3739_, 0);
v_isSharedCheck_3813_ = !lean_is_exclusive(v___x_3739_);
if (v_isSharedCheck_3813_ == 0)
{
v___x_3742_ = v___x_3739_;
v_isShared_3743_ = v_isSharedCheck_3813_;
goto v_resetjp_3741_;
}
else
{
lean_inc(v_a_3740_);
lean_dec(v___x_3739_);
v___x_3742_ = lean_box(0);
v_isShared_3743_ = v_isSharedCheck_3813_;
goto v_resetjp_3741_;
}
v_resetjp_3741_:
{
size_t v___x_3744_; size_t v___x_3745_; uint8_t v___x_3746_; 
v___x_3744_ = lean_ptr_addr(v_fvarId_3732_);
v___x_3745_ = lean_ptr_addr(v_fvarId_3737_);
v___x_3746_ = lean_usize_dec_eq(v___x_3744_, v___x_3745_);
if (v___x_3746_ == 0)
{
lean_object* v___x_3748_; uint8_t v_isShared_3749_; uint8_t v_isSharedCheck_3756_; 
lean_inc(v_i_3733_);
v_isSharedCheck_3756_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3756_ == 0)
{
lean_object* v_unused_3757_; lean_object* v_unused_3758_; lean_object* v_unused_3759_; lean_object* v_unused_3760_; 
v_unused_3757_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3757_);
v_unused_3758_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3758_);
v_unused_3759_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3759_);
v_unused_3760_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3760_);
v___x_3748_ = v_code_3434_;
v_isShared_3749_ = v_isSharedCheck_3756_;
goto v_resetjp_3747_;
}
else
{
lean_dec(v_code_3434_);
v___x_3748_ = lean_box(0);
v_isShared_3749_ = v_isSharedCheck_3756_;
goto v_resetjp_3747_;
}
v_resetjp_3747_:
{
lean_object* v___x_3751_; 
if (v_isShared_3749_ == 0)
{
lean_ctor_set(v___x_3748_, 3, v_a_3740_);
lean_ctor_set(v___x_3748_, 2, v___x_3738_);
lean_ctor_set(v___x_3748_, 0, v_fvarId_3737_);
v___x_3751_ = v___x_3748_;
goto v_reusejp_3750_;
}
else
{
lean_object* v_reuseFailAlloc_3755_; 
v_reuseFailAlloc_3755_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3755_, 0, v_fvarId_3737_);
lean_ctor_set(v_reuseFailAlloc_3755_, 1, v_i_3733_);
lean_ctor_set(v_reuseFailAlloc_3755_, 2, v___x_3738_);
lean_ctor_set(v_reuseFailAlloc_3755_, 3, v_a_3740_);
v___x_3751_ = v_reuseFailAlloc_3755_;
goto v_reusejp_3750_;
}
v_reusejp_3750_:
{
lean_object* v___x_3753_; 
if (v_isShared_3743_ == 0)
{
lean_ctor_set(v___x_3742_, 0, v___x_3751_);
v___x_3753_ = v___x_3742_;
goto v_reusejp_3752_;
}
else
{
lean_object* v_reuseFailAlloc_3754_; 
v_reuseFailAlloc_3754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3754_, 0, v___x_3751_);
v___x_3753_ = v_reuseFailAlloc_3754_;
goto v_reusejp_3752_;
}
v_reusejp_3752_:
{
return v___x_3753_;
}
}
}
}
else
{
uint8_t v___x_3761_; 
v___x_3761_ = lean_nat_dec_eq(v_i_3733_, v_i_3733_);
if (v___x_3761_ == 0)
{
lean_object* v___x_3763_; uint8_t v_isShared_3764_; uint8_t v_isSharedCheck_3771_; 
lean_inc(v_i_3733_);
v_isSharedCheck_3771_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3771_ == 0)
{
lean_object* v_unused_3772_; lean_object* v_unused_3773_; lean_object* v_unused_3774_; lean_object* v_unused_3775_; 
v_unused_3772_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3772_);
v_unused_3773_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3773_);
v_unused_3774_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3774_);
v_unused_3775_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3775_);
v___x_3763_ = v_code_3434_;
v_isShared_3764_ = v_isSharedCheck_3771_;
goto v_resetjp_3762_;
}
else
{
lean_dec(v_code_3434_);
v___x_3763_ = lean_box(0);
v_isShared_3764_ = v_isSharedCheck_3771_;
goto v_resetjp_3762_;
}
v_resetjp_3762_:
{
lean_object* v___x_3766_; 
if (v_isShared_3764_ == 0)
{
lean_ctor_set(v___x_3763_, 3, v_a_3740_);
lean_ctor_set(v___x_3763_, 2, v___x_3738_);
lean_ctor_set(v___x_3763_, 0, v_fvarId_3737_);
v___x_3766_ = v___x_3763_;
goto v_reusejp_3765_;
}
else
{
lean_object* v_reuseFailAlloc_3770_; 
v_reuseFailAlloc_3770_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3770_, 0, v_fvarId_3737_);
lean_ctor_set(v_reuseFailAlloc_3770_, 1, v_i_3733_);
lean_ctor_set(v_reuseFailAlloc_3770_, 2, v___x_3738_);
lean_ctor_set(v_reuseFailAlloc_3770_, 3, v_a_3740_);
v___x_3766_ = v_reuseFailAlloc_3770_;
goto v_reusejp_3765_;
}
v_reusejp_3765_:
{
lean_object* v___x_3768_; 
if (v_isShared_3743_ == 0)
{
lean_ctor_set(v___x_3742_, 0, v___x_3766_);
v___x_3768_ = v___x_3742_;
goto v_reusejp_3767_;
}
else
{
lean_object* v_reuseFailAlloc_3769_; 
v_reuseFailAlloc_3769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3769_, 0, v___x_3766_);
v___x_3768_ = v_reuseFailAlloc_3769_;
goto v_reusejp_3767_;
}
v_reusejp_3767_:
{
return v___x_3768_;
}
}
}
}
else
{
size_t v___x_3776_; size_t v___x_3777_; uint8_t v___x_3778_; 
v___x_3776_ = lean_ptr_addr(v_y_3734_);
v___x_3777_ = lean_ptr_addr(v___x_3738_);
v___x_3778_ = lean_usize_dec_eq(v___x_3776_, v___x_3777_);
if (v___x_3778_ == 0)
{
lean_object* v___x_3780_; uint8_t v_isShared_3781_; uint8_t v_isSharedCheck_3788_; 
lean_inc(v_i_3733_);
v_isSharedCheck_3788_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3788_ == 0)
{
lean_object* v_unused_3789_; lean_object* v_unused_3790_; lean_object* v_unused_3791_; lean_object* v_unused_3792_; 
v_unused_3789_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3789_);
v_unused_3790_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3790_);
v_unused_3791_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3791_);
v_unused_3792_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3792_);
v___x_3780_ = v_code_3434_;
v_isShared_3781_ = v_isSharedCheck_3788_;
goto v_resetjp_3779_;
}
else
{
lean_dec(v_code_3434_);
v___x_3780_ = lean_box(0);
v_isShared_3781_ = v_isSharedCheck_3788_;
goto v_resetjp_3779_;
}
v_resetjp_3779_:
{
lean_object* v___x_3783_; 
if (v_isShared_3781_ == 0)
{
lean_ctor_set(v___x_3780_, 3, v_a_3740_);
lean_ctor_set(v___x_3780_, 2, v___x_3738_);
lean_ctor_set(v___x_3780_, 0, v_fvarId_3737_);
v___x_3783_ = v___x_3780_;
goto v_reusejp_3782_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v_fvarId_3737_);
lean_ctor_set(v_reuseFailAlloc_3787_, 1, v_i_3733_);
lean_ctor_set(v_reuseFailAlloc_3787_, 2, v___x_3738_);
lean_ctor_set(v_reuseFailAlloc_3787_, 3, v_a_3740_);
v___x_3783_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3782_;
}
v_reusejp_3782_:
{
lean_object* v___x_3785_; 
if (v_isShared_3743_ == 0)
{
lean_ctor_set(v___x_3742_, 0, v___x_3783_);
v___x_3785_ = v___x_3742_;
goto v_reusejp_3784_;
}
else
{
lean_object* v_reuseFailAlloc_3786_; 
v_reuseFailAlloc_3786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3786_, 0, v___x_3783_);
v___x_3785_ = v_reuseFailAlloc_3786_;
goto v_reusejp_3784_;
}
v_reusejp_3784_:
{
return v___x_3785_;
}
}
}
}
else
{
size_t v___x_3793_; size_t v___x_3794_; uint8_t v___x_3795_; 
v___x_3793_ = lean_ptr_addr(v_k_3735_);
v___x_3794_ = lean_ptr_addr(v_a_3740_);
v___x_3795_ = lean_usize_dec_eq(v___x_3793_, v___x_3794_);
if (v___x_3795_ == 0)
{
lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3805_; 
lean_inc(v_i_3733_);
v_isSharedCheck_3805_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3805_ == 0)
{
lean_object* v_unused_3806_; lean_object* v_unused_3807_; lean_object* v_unused_3808_; lean_object* v_unused_3809_; 
v_unused_3806_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3806_);
v_unused_3807_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3807_);
v_unused_3808_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3808_);
v_unused_3809_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3809_);
v___x_3797_ = v_code_3434_;
v_isShared_3798_ = v_isSharedCheck_3805_;
goto v_resetjp_3796_;
}
else
{
lean_dec(v_code_3434_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3805_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v___x_3800_; 
if (v_isShared_3798_ == 0)
{
lean_ctor_set(v___x_3797_, 3, v_a_3740_);
lean_ctor_set(v___x_3797_, 2, v___x_3738_);
lean_ctor_set(v___x_3797_, 0, v_fvarId_3737_);
v___x_3800_ = v___x_3797_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3804_; 
v_reuseFailAlloc_3804_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3804_, 0, v_fvarId_3737_);
lean_ctor_set(v_reuseFailAlloc_3804_, 1, v_i_3733_);
lean_ctor_set(v_reuseFailAlloc_3804_, 2, v___x_3738_);
lean_ctor_set(v_reuseFailAlloc_3804_, 3, v_a_3740_);
v___x_3800_ = v_reuseFailAlloc_3804_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
lean_object* v___x_3802_; 
if (v_isShared_3743_ == 0)
{
lean_ctor_set(v___x_3742_, 0, v___x_3800_);
v___x_3802_ = v___x_3742_;
goto v_reusejp_3801_;
}
else
{
lean_object* v_reuseFailAlloc_3803_; 
v_reuseFailAlloc_3803_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3803_, 0, v___x_3800_);
v___x_3802_ = v_reuseFailAlloc_3803_;
goto v_reusejp_3801_;
}
v_reusejp_3801_:
{
return v___x_3802_;
}
}
}
}
else
{
lean_object* v___x_3811_; 
lean_dec(v_a_3740_);
lean_dec(v___x_3738_);
lean_dec(v_fvarId_3737_);
if (v_isShared_3743_ == 0)
{
lean_ctor_set(v___x_3742_, 0, v_code_3434_);
v___x_3811_ = v___x_3742_;
goto v_reusejp_3810_;
}
else
{
lean_object* v_reuseFailAlloc_3812_; 
v_reuseFailAlloc_3812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3812_, 0, v_code_3434_);
v___x_3811_ = v_reuseFailAlloc_3812_;
goto v_reusejp_3810_;
}
v_reusejp_3810_:
{
return v___x_3811_;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_3738_);
lean_dec(v_fvarId_3737_);
lean_dec_ref_known(v_code_3434_, 4);
return v___x_3739_;
}
}
else
{
lean_object* v___x_3814_; 
lean_dec_ref_known(v_code_3434_, 4);
v___x_3814_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_3814_;
}
}
case 8:
{
lean_object* v_fvarId_3815_; lean_object* v_i_3816_; lean_object* v_y_3817_; lean_object* v_k_3818_; lean_object* v___x_3819_; 
v_fvarId_3815_ = lean_ctor_get(v_code_3434_, 0);
v_i_3816_ = lean_ctor_get(v_code_3434_, 1);
v_y_3817_ = lean_ctor_get(v_code_3434_, 2);
v_k_3818_ = lean_ctor_get(v_code_3434_, 3);
lean_inc(v_fvarId_3815_);
v___x_3819_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_fvarId_3815_, v_t_3433_);
if (!lean_is_scalar(v___x_3819_))
{
lean_object* v_fvarId_3820_; lean_object* v___x_3821_; 
v_fvarId_3820_ = lean_ctor_get(v___x_3819_, 0);
lean_inc(v_fvarId_3820_);
lean_dec_ref_known(v___x_3819_, 1);
lean_inc(v_y_3817_);
v___x_3821_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_y_3817_, v_t_3433_);
if (!lean_is_scalar(v___x_3821_))
{
lean_object* v_fvarId_3822_; lean_object* v___x_3823_; 
v_fvarId_3822_ = lean_ctor_get(v___x_3821_, 0);
lean_inc(v_fvarId_3822_);
lean_dec_ref_known(v___x_3821_, 1);
lean_inc_ref(v_k_3818_);
v___x_3823_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_3818_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_3823_) == 0)
{
lean_object* v_a_3824_; lean_object* v___x_3826_; uint8_t v_isShared_3827_; uint8_t v_isSharedCheck_3897_; 
v_a_3824_ = lean_ctor_get(v___x_3823_, 0);
v_isSharedCheck_3897_ = !lean_is_exclusive(v___x_3823_);
if (v_isSharedCheck_3897_ == 0)
{
v___x_3826_ = v___x_3823_;
v_isShared_3827_ = v_isSharedCheck_3897_;
goto v_resetjp_3825_;
}
else
{
lean_inc(v_a_3824_);
lean_dec(v___x_3823_);
v___x_3826_ = lean_box(0);
v_isShared_3827_ = v_isSharedCheck_3897_;
goto v_resetjp_3825_;
}
v_resetjp_3825_:
{
size_t v___x_3828_; size_t v___x_3829_; uint8_t v___x_3830_; 
v___x_3828_ = lean_ptr_addr(v_fvarId_3815_);
v___x_3829_ = lean_ptr_addr(v_fvarId_3820_);
v___x_3830_ = lean_usize_dec_eq(v___x_3828_, v___x_3829_);
if (v___x_3830_ == 0)
{
lean_object* v___x_3832_; uint8_t v_isShared_3833_; uint8_t v_isSharedCheck_3840_; 
lean_inc(v_i_3816_);
v_isSharedCheck_3840_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3840_ == 0)
{
lean_object* v_unused_3841_; lean_object* v_unused_3842_; lean_object* v_unused_3843_; lean_object* v_unused_3844_; 
v_unused_3841_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3841_);
v_unused_3842_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3842_);
v_unused_3843_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3843_);
v_unused_3844_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3844_);
v___x_3832_ = v_code_3434_;
v_isShared_3833_ = v_isSharedCheck_3840_;
goto v_resetjp_3831_;
}
else
{
lean_dec(v_code_3434_);
v___x_3832_ = lean_box(0);
v_isShared_3833_ = v_isSharedCheck_3840_;
goto v_resetjp_3831_;
}
v_resetjp_3831_:
{
lean_object* v___x_3835_; 
if (v_isShared_3833_ == 0)
{
lean_ctor_set(v___x_3832_, 3, v_a_3824_);
lean_ctor_set(v___x_3832_, 2, v_fvarId_3822_);
lean_ctor_set(v___x_3832_, 0, v_fvarId_3820_);
v___x_3835_ = v___x_3832_;
goto v_reusejp_3834_;
}
else
{
lean_object* v_reuseFailAlloc_3839_; 
v_reuseFailAlloc_3839_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3839_, 0, v_fvarId_3820_);
lean_ctor_set(v_reuseFailAlloc_3839_, 1, v_i_3816_);
lean_ctor_set(v_reuseFailAlloc_3839_, 2, v_fvarId_3822_);
lean_ctor_set(v_reuseFailAlloc_3839_, 3, v_a_3824_);
v___x_3835_ = v_reuseFailAlloc_3839_;
goto v_reusejp_3834_;
}
v_reusejp_3834_:
{
lean_object* v___x_3837_; 
if (v_isShared_3827_ == 0)
{
lean_ctor_set(v___x_3826_, 0, v___x_3835_);
v___x_3837_ = v___x_3826_;
goto v_reusejp_3836_;
}
else
{
lean_object* v_reuseFailAlloc_3838_; 
v_reuseFailAlloc_3838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3838_, 0, v___x_3835_);
v___x_3837_ = v_reuseFailAlloc_3838_;
goto v_reusejp_3836_;
}
v_reusejp_3836_:
{
return v___x_3837_;
}
}
}
}
else
{
uint8_t v___x_3845_; 
v___x_3845_ = lean_nat_dec_eq(v_i_3816_, v_i_3816_);
if (v___x_3845_ == 0)
{
lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3855_; 
lean_inc(v_i_3816_);
v_isSharedCheck_3855_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3855_ == 0)
{
lean_object* v_unused_3856_; lean_object* v_unused_3857_; lean_object* v_unused_3858_; lean_object* v_unused_3859_; 
v_unused_3856_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3856_);
v_unused_3857_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3857_);
v_unused_3858_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3858_);
v_unused_3859_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3859_);
v___x_3847_ = v_code_3434_;
v_isShared_3848_ = v_isSharedCheck_3855_;
goto v_resetjp_3846_;
}
else
{
lean_dec(v_code_3434_);
v___x_3847_ = lean_box(0);
v_isShared_3848_ = v_isSharedCheck_3855_;
goto v_resetjp_3846_;
}
v_resetjp_3846_:
{
lean_object* v___x_3850_; 
if (v_isShared_3848_ == 0)
{
lean_ctor_set(v___x_3847_, 3, v_a_3824_);
lean_ctor_set(v___x_3847_, 2, v_fvarId_3822_);
lean_ctor_set(v___x_3847_, 0, v_fvarId_3820_);
v___x_3850_ = v___x_3847_;
goto v_reusejp_3849_;
}
else
{
lean_object* v_reuseFailAlloc_3854_; 
v_reuseFailAlloc_3854_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3854_, 0, v_fvarId_3820_);
lean_ctor_set(v_reuseFailAlloc_3854_, 1, v_i_3816_);
lean_ctor_set(v_reuseFailAlloc_3854_, 2, v_fvarId_3822_);
lean_ctor_set(v_reuseFailAlloc_3854_, 3, v_a_3824_);
v___x_3850_ = v_reuseFailAlloc_3854_;
goto v_reusejp_3849_;
}
v_reusejp_3849_:
{
lean_object* v___x_3852_; 
if (v_isShared_3827_ == 0)
{
lean_ctor_set(v___x_3826_, 0, v___x_3850_);
v___x_3852_ = v___x_3826_;
goto v_reusejp_3851_;
}
else
{
lean_object* v_reuseFailAlloc_3853_; 
v_reuseFailAlloc_3853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3853_, 0, v___x_3850_);
v___x_3852_ = v_reuseFailAlloc_3853_;
goto v_reusejp_3851_;
}
v_reusejp_3851_:
{
return v___x_3852_;
}
}
}
}
else
{
size_t v___x_3860_; size_t v___x_3861_; uint8_t v___x_3862_; 
v___x_3860_ = lean_ptr_addr(v_y_3817_);
v___x_3861_ = lean_ptr_addr(v_fvarId_3822_);
v___x_3862_ = lean_usize_dec_eq(v___x_3860_, v___x_3861_);
if (v___x_3862_ == 0)
{
lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3872_; 
lean_inc(v_i_3816_);
v_isSharedCheck_3872_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3872_ == 0)
{
lean_object* v_unused_3873_; lean_object* v_unused_3874_; lean_object* v_unused_3875_; lean_object* v_unused_3876_; 
v_unused_3873_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3873_);
v_unused_3874_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3874_);
v_unused_3875_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3875_);
v_unused_3876_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3876_);
v___x_3864_ = v_code_3434_;
v_isShared_3865_ = v_isSharedCheck_3872_;
goto v_resetjp_3863_;
}
else
{
lean_dec(v_code_3434_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3872_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
lean_object* v___x_3867_; 
if (v_isShared_3865_ == 0)
{
lean_ctor_set(v___x_3864_, 3, v_a_3824_);
lean_ctor_set(v___x_3864_, 2, v_fvarId_3822_);
lean_ctor_set(v___x_3864_, 0, v_fvarId_3820_);
v___x_3867_ = v___x_3864_;
goto v_reusejp_3866_;
}
else
{
lean_object* v_reuseFailAlloc_3871_; 
v_reuseFailAlloc_3871_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3871_, 0, v_fvarId_3820_);
lean_ctor_set(v_reuseFailAlloc_3871_, 1, v_i_3816_);
lean_ctor_set(v_reuseFailAlloc_3871_, 2, v_fvarId_3822_);
lean_ctor_set(v_reuseFailAlloc_3871_, 3, v_a_3824_);
v___x_3867_ = v_reuseFailAlloc_3871_;
goto v_reusejp_3866_;
}
v_reusejp_3866_:
{
lean_object* v___x_3869_; 
if (v_isShared_3827_ == 0)
{
lean_ctor_set(v___x_3826_, 0, v___x_3867_);
v___x_3869_ = v___x_3826_;
goto v_reusejp_3868_;
}
else
{
lean_object* v_reuseFailAlloc_3870_; 
v_reuseFailAlloc_3870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3870_, 0, v___x_3867_);
v___x_3869_ = v_reuseFailAlloc_3870_;
goto v_reusejp_3868_;
}
v_reusejp_3868_:
{
return v___x_3869_;
}
}
}
}
else
{
size_t v___x_3877_; size_t v___x_3878_; uint8_t v___x_3879_; 
v___x_3877_ = lean_ptr_addr(v_k_3818_);
v___x_3878_ = lean_ptr_addr(v_a_3824_);
v___x_3879_ = lean_usize_dec_eq(v___x_3877_, v___x_3878_);
if (v___x_3879_ == 0)
{
lean_object* v___x_3881_; uint8_t v_isShared_3882_; uint8_t v_isSharedCheck_3889_; 
lean_inc(v_i_3816_);
v_isSharedCheck_3889_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3889_ == 0)
{
lean_object* v_unused_3890_; lean_object* v_unused_3891_; lean_object* v_unused_3892_; lean_object* v_unused_3893_; 
v_unused_3890_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3890_);
v_unused_3891_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3891_);
v_unused_3892_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3892_);
v_unused_3893_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3893_);
v___x_3881_ = v_code_3434_;
v_isShared_3882_ = v_isSharedCheck_3889_;
goto v_resetjp_3880_;
}
else
{
lean_dec(v_code_3434_);
v___x_3881_ = lean_box(0);
v_isShared_3882_ = v_isSharedCheck_3889_;
goto v_resetjp_3880_;
}
v_resetjp_3880_:
{
lean_object* v___x_3884_; 
if (v_isShared_3882_ == 0)
{
lean_ctor_set(v___x_3881_, 3, v_a_3824_);
lean_ctor_set(v___x_3881_, 2, v_fvarId_3822_);
lean_ctor_set(v___x_3881_, 0, v_fvarId_3820_);
v___x_3884_ = v___x_3881_;
goto v_reusejp_3883_;
}
else
{
lean_object* v_reuseFailAlloc_3888_; 
v_reuseFailAlloc_3888_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3888_, 0, v_fvarId_3820_);
lean_ctor_set(v_reuseFailAlloc_3888_, 1, v_i_3816_);
lean_ctor_set(v_reuseFailAlloc_3888_, 2, v_fvarId_3822_);
lean_ctor_set(v_reuseFailAlloc_3888_, 3, v_a_3824_);
v___x_3884_ = v_reuseFailAlloc_3888_;
goto v_reusejp_3883_;
}
v_reusejp_3883_:
{
lean_object* v___x_3886_; 
if (v_isShared_3827_ == 0)
{
lean_ctor_set(v___x_3826_, 0, v___x_3884_);
v___x_3886_ = v___x_3826_;
goto v_reusejp_3885_;
}
else
{
lean_object* v_reuseFailAlloc_3887_; 
v_reuseFailAlloc_3887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3887_, 0, v___x_3884_);
v___x_3886_ = v_reuseFailAlloc_3887_;
goto v_reusejp_3885_;
}
v_reusejp_3885_:
{
return v___x_3886_;
}
}
}
}
else
{
lean_object* v___x_3895_; 
lean_dec(v_a_3824_);
lean_dec(v_fvarId_3822_);
lean_dec(v_fvarId_3820_);
if (v_isShared_3827_ == 0)
{
lean_ctor_set(v___x_3826_, 0, v_code_3434_);
v___x_3895_ = v___x_3826_;
goto v_reusejp_3894_;
}
else
{
lean_object* v_reuseFailAlloc_3896_; 
v_reuseFailAlloc_3896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3896_, 0, v_code_3434_);
v___x_3895_ = v_reuseFailAlloc_3896_;
goto v_reusejp_3894_;
}
v_reusejp_3894_:
{
return v___x_3895_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fvarId_3822_);
lean_dec(v_fvarId_3820_);
lean_dec_ref_known(v_code_3434_, 4);
return v___x_3823_;
}
}
else
{
lean_object* v___x_3898_; 
lean_dec(v_fvarId_3820_);
lean_dec_ref_known(v_code_3434_, 4);
v___x_3898_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_3898_;
}
}
else
{
lean_object* v___x_3899_; 
lean_dec_ref_known(v_code_3434_, 4);
v___x_3899_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_3899_;
}
}
case 9:
{
lean_object* v_fvarId_3900_; lean_object* v_i_3901_; lean_object* v_offset_3902_; lean_object* v_y_3903_; lean_object* v_ty_3904_; lean_object* v_k_3905_; lean_object* v___x_3906_; 
v_fvarId_3900_ = lean_ctor_get(v_code_3434_, 0);
v_i_3901_ = lean_ctor_get(v_code_3434_, 1);
v_offset_3902_ = lean_ctor_get(v_code_3434_, 2);
v_y_3903_ = lean_ctor_get(v_code_3434_, 3);
v_ty_3904_ = lean_ctor_get(v_code_3434_, 4);
v_k_3905_ = lean_ctor_get(v_code_3434_, 5);
lean_inc(v_fvarId_3900_);
v___x_3906_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_fvarId_3900_, v_t_3433_);
if (!lean_is_scalar(v___x_3906_))
{
lean_object* v_fvarId_3907_; lean_object* v___x_3908_; 
v_fvarId_3907_ = lean_ctor_get(v___x_3906_, 0);
lean_inc(v_fvarId_3907_);
lean_dec_ref_known(v___x_3906_, 1);
lean_inc(v_y_3903_);
v___x_3908_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_y_3903_, v_t_3433_);
if (!lean_is_scalar(v___x_3908_))
{
lean_object* v_fvarId_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; 
v_fvarId_3909_ = lean_ctor_get(v___x_3908_, 0);
lean_inc(v_fvarId_3909_);
lean_dec_ref_known(v___x_3908_, 1);
lean_inc_ref(v_ty_3904_);
v___x_3910_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_3432_, v_a_3435_, v_t_3433_, v_ty_3904_);
lean_inc_ref(v_k_3905_);
v___x_3911_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_3905_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_3911_) == 0)
{
lean_object* v_a_3912_; lean_object* v___x_3914_; uint8_t v_isShared_3915_; uint8_t v_isSharedCheck_4029_; 
v_a_3912_ = lean_ctor_get(v___x_3911_, 0);
v_isSharedCheck_4029_ = !lean_is_exclusive(v___x_3911_);
if (v_isSharedCheck_4029_ == 0)
{
v___x_3914_ = v___x_3911_;
v_isShared_3915_ = v_isSharedCheck_4029_;
goto v_resetjp_3913_;
}
else
{
lean_inc(v_a_3912_);
lean_dec(v___x_3911_);
v___x_3914_ = lean_box(0);
v_isShared_3915_ = v_isSharedCheck_4029_;
goto v_resetjp_3913_;
}
v_resetjp_3913_:
{
size_t v___x_3916_; size_t v___x_3917_; uint8_t v___x_3918_; 
v___x_3916_ = lean_ptr_addr(v_fvarId_3900_);
v___x_3917_ = lean_ptr_addr(v_fvarId_3907_);
v___x_3918_ = lean_usize_dec_eq(v___x_3916_, v___x_3917_);
if (v___x_3918_ == 0)
{
lean_object* v___x_3920_; uint8_t v_isShared_3921_; uint8_t v_isSharedCheck_3928_; 
lean_inc(v_offset_3902_);
lean_inc(v_i_3901_);
v_isSharedCheck_3928_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3928_ == 0)
{
lean_object* v_unused_3929_; lean_object* v_unused_3930_; lean_object* v_unused_3931_; lean_object* v_unused_3932_; lean_object* v_unused_3933_; lean_object* v_unused_3934_; 
v_unused_3929_ = lean_ctor_get(v_code_3434_, 5);
lean_dec(v_unused_3929_);
v_unused_3930_ = lean_ctor_get(v_code_3434_, 4);
lean_dec(v_unused_3930_);
v_unused_3931_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3931_);
v_unused_3932_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3932_);
v_unused_3933_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3933_);
v_unused_3934_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3934_);
v___x_3920_ = v_code_3434_;
v_isShared_3921_ = v_isSharedCheck_3928_;
goto v_resetjp_3919_;
}
else
{
lean_dec(v_code_3434_);
v___x_3920_ = lean_box(0);
v_isShared_3921_ = v_isSharedCheck_3928_;
goto v_resetjp_3919_;
}
v_resetjp_3919_:
{
lean_object* v___x_3923_; 
if (v_isShared_3921_ == 0)
{
lean_ctor_set(v___x_3920_, 5, v_a_3912_);
lean_ctor_set(v___x_3920_, 4, v___x_3910_);
lean_ctor_set(v___x_3920_, 3, v_fvarId_3909_);
lean_ctor_set(v___x_3920_, 0, v_fvarId_3907_);
v___x_3923_ = v___x_3920_;
goto v_reusejp_3922_;
}
else
{
lean_object* v_reuseFailAlloc_3927_; 
v_reuseFailAlloc_3927_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3927_, 0, v_fvarId_3907_);
lean_ctor_set(v_reuseFailAlloc_3927_, 1, v_i_3901_);
lean_ctor_set(v_reuseFailAlloc_3927_, 2, v_offset_3902_);
lean_ctor_set(v_reuseFailAlloc_3927_, 3, v_fvarId_3909_);
lean_ctor_set(v_reuseFailAlloc_3927_, 4, v___x_3910_);
lean_ctor_set(v_reuseFailAlloc_3927_, 5, v_a_3912_);
v___x_3923_ = v_reuseFailAlloc_3927_;
goto v_reusejp_3922_;
}
v_reusejp_3922_:
{
lean_object* v___x_3925_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 0, v___x_3923_);
v___x_3925_ = v___x_3914_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3926_; 
v_reuseFailAlloc_3926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3926_, 0, v___x_3923_);
v___x_3925_ = v_reuseFailAlloc_3926_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
return v___x_3925_;
}
}
}
}
else
{
uint8_t v___x_3935_; 
v___x_3935_ = lean_nat_dec_eq(v_i_3901_, v_i_3901_);
if (v___x_3935_ == 0)
{
lean_object* v___x_3937_; uint8_t v_isShared_3938_; uint8_t v_isSharedCheck_3945_; 
lean_inc(v_offset_3902_);
lean_inc(v_i_3901_);
v_isSharedCheck_3945_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3945_ == 0)
{
lean_object* v_unused_3946_; lean_object* v_unused_3947_; lean_object* v_unused_3948_; lean_object* v_unused_3949_; lean_object* v_unused_3950_; lean_object* v_unused_3951_; 
v_unused_3946_ = lean_ctor_get(v_code_3434_, 5);
lean_dec(v_unused_3946_);
v_unused_3947_ = lean_ctor_get(v_code_3434_, 4);
lean_dec(v_unused_3947_);
v_unused_3948_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3948_);
v_unused_3949_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3949_);
v_unused_3950_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3950_);
v_unused_3951_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3951_);
v___x_3937_ = v_code_3434_;
v_isShared_3938_ = v_isSharedCheck_3945_;
goto v_resetjp_3936_;
}
else
{
lean_dec(v_code_3434_);
v___x_3937_ = lean_box(0);
v_isShared_3938_ = v_isSharedCheck_3945_;
goto v_resetjp_3936_;
}
v_resetjp_3936_:
{
lean_object* v___x_3940_; 
if (v_isShared_3938_ == 0)
{
lean_ctor_set(v___x_3937_, 5, v_a_3912_);
lean_ctor_set(v___x_3937_, 4, v___x_3910_);
lean_ctor_set(v___x_3937_, 3, v_fvarId_3909_);
lean_ctor_set(v___x_3937_, 0, v_fvarId_3907_);
v___x_3940_ = v___x_3937_;
goto v_reusejp_3939_;
}
else
{
lean_object* v_reuseFailAlloc_3944_; 
v_reuseFailAlloc_3944_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3944_, 0, v_fvarId_3907_);
lean_ctor_set(v_reuseFailAlloc_3944_, 1, v_i_3901_);
lean_ctor_set(v_reuseFailAlloc_3944_, 2, v_offset_3902_);
lean_ctor_set(v_reuseFailAlloc_3944_, 3, v_fvarId_3909_);
lean_ctor_set(v_reuseFailAlloc_3944_, 4, v___x_3910_);
lean_ctor_set(v_reuseFailAlloc_3944_, 5, v_a_3912_);
v___x_3940_ = v_reuseFailAlloc_3944_;
goto v_reusejp_3939_;
}
v_reusejp_3939_:
{
lean_object* v___x_3942_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 0, v___x_3940_);
v___x_3942_ = v___x_3914_;
goto v_reusejp_3941_;
}
else
{
lean_object* v_reuseFailAlloc_3943_; 
v_reuseFailAlloc_3943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3943_, 0, v___x_3940_);
v___x_3942_ = v_reuseFailAlloc_3943_;
goto v_reusejp_3941_;
}
v_reusejp_3941_:
{
return v___x_3942_;
}
}
}
}
else
{
uint8_t v___x_3952_; 
v___x_3952_ = lean_nat_dec_eq(v_offset_3902_, v_offset_3902_);
if (v___x_3952_ == 0)
{
lean_object* v___x_3954_; uint8_t v_isShared_3955_; uint8_t v_isSharedCheck_3962_; 
lean_inc(v_offset_3902_);
lean_inc(v_i_3901_);
v_isSharedCheck_3962_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3962_ == 0)
{
lean_object* v_unused_3963_; lean_object* v_unused_3964_; lean_object* v_unused_3965_; lean_object* v_unused_3966_; lean_object* v_unused_3967_; lean_object* v_unused_3968_; 
v_unused_3963_ = lean_ctor_get(v_code_3434_, 5);
lean_dec(v_unused_3963_);
v_unused_3964_ = lean_ctor_get(v_code_3434_, 4);
lean_dec(v_unused_3964_);
v_unused_3965_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3965_);
v_unused_3966_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3966_);
v_unused_3967_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3967_);
v_unused_3968_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3968_);
v___x_3954_ = v_code_3434_;
v_isShared_3955_ = v_isSharedCheck_3962_;
goto v_resetjp_3953_;
}
else
{
lean_dec(v_code_3434_);
v___x_3954_ = lean_box(0);
v_isShared_3955_ = v_isSharedCheck_3962_;
goto v_resetjp_3953_;
}
v_resetjp_3953_:
{
lean_object* v___x_3957_; 
if (v_isShared_3955_ == 0)
{
lean_ctor_set(v___x_3954_, 5, v_a_3912_);
lean_ctor_set(v___x_3954_, 4, v___x_3910_);
lean_ctor_set(v___x_3954_, 3, v_fvarId_3909_);
lean_ctor_set(v___x_3954_, 0, v_fvarId_3907_);
v___x_3957_ = v___x_3954_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3961_; 
v_reuseFailAlloc_3961_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3961_, 0, v_fvarId_3907_);
lean_ctor_set(v_reuseFailAlloc_3961_, 1, v_i_3901_);
lean_ctor_set(v_reuseFailAlloc_3961_, 2, v_offset_3902_);
lean_ctor_set(v_reuseFailAlloc_3961_, 3, v_fvarId_3909_);
lean_ctor_set(v_reuseFailAlloc_3961_, 4, v___x_3910_);
lean_ctor_set(v_reuseFailAlloc_3961_, 5, v_a_3912_);
v___x_3957_ = v_reuseFailAlloc_3961_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
lean_object* v___x_3959_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 0, v___x_3957_);
v___x_3959_ = v___x_3914_;
goto v_reusejp_3958_;
}
else
{
lean_object* v_reuseFailAlloc_3960_; 
v_reuseFailAlloc_3960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3960_, 0, v___x_3957_);
v___x_3959_ = v_reuseFailAlloc_3960_;
goto v_reusejp_3958_;
}
v_reusejp_3958_:
{
return v___x_3959_;
}
}
}
}
else
{
size_t v___x_3969_; size_t v___x_3970_; uint8_t v___x_3971_; 
v___x_3969_ = lean_ptr_addr(v_y_3903_);
v___x_3970_ = lean_ptr_addr(v_fvarId_3909_);
v___x_3971_ = lean_usize_dec_eq(v___x_3969_, v___x_3970_);
if (v___x_3971_ == 0)
{
lean_object* v___x_3973_; uint8_t v_isShared_3974_; uint8_t v_isSharedCheck_3981_; 
lean_inc(v_offset_3902_);
lean_inc(v_i_3901_);
v_isSharedCheck_3981_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_3981_ == 0)
{
lean_object* v_unused_3982_; lean_object* v_unused_3983_; lean_object* v_unused_3984_; lean_object* v_unused_3985_; lean_object* v_unused_3986_; lean_object* v_unused_3987_; 
v_unused_3982_ = lean_ctor_get(v_code_3434_, 5);
lean_dec(v_unused_3982_);
v_unused_3983_ = lean_ctor_get(v_code_3434_, 4);
lean_dec(v_unused_3983_);
v_unused_3984_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_3984_);
v_unused_3985_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_3985_);
v_unused_3986_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_3986_);
v_unused_3987_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_3987_);
v___x_3973_ = v_code_3434_;
v_isShared_3974_ = v_isSharedCheck_3981_;
goto v_resetjp_3972_;
}
else
{
lean_dec(v_code_3434_);
v___x_3973_ = lean_box(0);
v_isShared_3974_ = v_isSharedCheck_3981_;
goto v_resetjp_3972_;
}
v_resetjp_3972_:
{
lean_object* v___x_3976_; 
if (v_isShared_3974_ == 0)
{
lean_ctor_set(v___x_3973_, 5, v_a_3912_);
lean_ctor_set(v___x_3973_, 4, v___x_3910_);
lean_ctor_set(v___x_3973_, 3, v_fvarId_3909_);
lean_ctor_set(v___x_3973_, 0, v_fvarId_3907_);
v___x_3976_ = v___x_3973_;
goto v_reusejp_3975_;
}
else
{
lean_object* v_reuseFailAlloc_3980_; 
v_reuseFailAlloc_3980_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3980_, 0, v_fvarId_3907_);
lean_ctor_set(v_reuseFailAlloc_3980_, 1, v_i_3901_);
lean_ctor_set(v_reuseFailAlloc_3980_, 2, v_offset_3902_);
lean_ctor_set(v_reuseFailAlloc_3980_, 3, v_fvarId_3909_);
lean_ctor_set(v_reuseFailAlloc_3980_, 4, v___x_3910_);
lean_ctor_set(v_reuseFailAlloc_3980_, 5, v_a_3912_);
v___x_3976_ = v_reuseFailAlloc_3980_;
goto v_reusejp_3975_;
}
v_reusejp_3975_:
{
lean_object* v___x_3978_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 0, v___x_3976_);
v___x_3978_ = v___x_3914_;
goto v_reusejp_3977_;
}
else
{
lean_object* v_reuseFailAlloc_3979_; 
v_reuseFailAlloc_3979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3979_, 0, v___x_3976_);
v___x_3978_ = v_reuseFailAlloc_3979_;
goto v_reusejp_3977_;
}
v_reusejp_3977_:
{
return v___x_3978_;
}
}
}
}
else
{
size_t v___x_3988_; size_t v___x_3989_; uint8_t v___x_3990_; 
v___x_3988_ = lean_ptr_addr(v_ty_3904_);
v___x_3989_ = lean_ptr_addr(v___x_3910_);
v___x_3990_ = lean_usize_dec_eq(v___x_3988_, v___x_3989_);
if (v___x_3990_ == 0)
{
lean_object* v___x_3992_; uint8_t v_isShared_3993_; uint8_t v_isSharedCheck_4000_; 
lean_inc(v_offset_3902_);
lean_inc(v_i_3901_);
v_isSharedCheck_4000_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4000_ == 0)
{
lean_object* v_unused_4001_; lean_object* v_unused_4002_; lean_object* v_unused_4003_; lean_object* v_unused_4004_; lean_object* v_unused_4005_; lean_object* v_unused_4006_; 
v_unused_4001_ = lean_ctor_get(v_code_3434_, 5);
lean_dec(v_unused_4001_);
v_unused_4002_ = lean_ctor_get(v_code_3434_, 4);
lean_dec(v_unused_4002_);
v_unused_4003_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_4003_);
v_unused_4004_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4004_);
v_unused_4005_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4005_);
v_unused_4006_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4006_);
v___x_3992_ = v_code_3434_;
v_isShared_3993_ = v_isSharedCheck_4000_;
goto v_resetjp_3991_;
}
else
{
lean_dec(v_code_3434_);
v___x_3992_ = lean_box(0);
v_isShared_3993_ = v_isSharedCheck_4000_;
goto v_resetjp_3991_;
}
v_resetjp_3991_:
{
lean_object* v___x_3995_; 
if (v_isShared_3993_ == 0)
{
lean_ctor_set(v___x_3992_, 5, v_a_3912_);
lean_ctor_set(v___x_3992_, 4, v___x_3910_);
lean_ctor_set(v___x_3992_, 3, v_fvarId_3909_);
lean_ctor_set(v___x_3992_, 0, v_fvarId_3907_);
v___x_3995_ = v___x_3992_;
goto v_reusejp_3994_;
}
else
{
lean_object* v_reuseFailAlloc_3999_; 
v_reuseFailAlloc_3999_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3999_, 0, v_fvarId_3907_);
lean_ctor_set(v_reuseFailAlloc_3999_, 1, v_i_3901_);
lean_ctor_set(v_reuseFailAlloc_3999_, 2, v_offset_3902_);
lean_ctor_set(v_reuseFailAlloc_3999_, 3, v_fvarId_3909_);
lean_ctor_set(v_reuseFailAlloc_3999_, 4, v___x_3910_);
lean_ctor_set(v_reuseFailAlloc_3999_, 5, v_a_3912_);
v___x_3995_ = v_reuseFailAlloc_3999_;
goto v_reusejp_3994_;
}
v_reusejp_3994_:
{
lean_object* v___x_3997_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 0, v___x_3995_);
v___x_3997_ = v___x_3914_;
goto v_reusejp_3996_;
}
else
{
lean_object* v_reuseFailAlloc_3998_; 
v_reuseFailAlloc_3998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3998_, 0, v___x_3995_);
v___x_3997_ = v_reuseFailAlloc_3998_;
goto v_reusejp_3996_;
}
v_reusejp_3996_:
{
return v___x_3997_;
}
}
}
}
else
{
size_t v___x_4007_; size_t v___x_4008_; uint8_t v___x_4009_; 
v___x_4007_ = lean_ptr_addr(v_k_3905_);
v___x_4008_ = lean_ptr_addr(v_a_3912_);
v___x_4009_ = lean_usize_dec_eq(v___x_4007_, v___x_4008_);
if (v___x_4009_ == 0)
{
lean_object* v___x_4011_; uint8_t v_isShared_4012_; uint8_t v_isSharedCheck_4019_; 
lean_inc(v_offset_3902_);
lean_inc(v_i_3901_);
v_isSharedCheck_4019_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4019_ == 0)
{
lean_object* v_unused_4020_; lean_object* v_unused_4021_; lean_object* v_unused_4022_; lean_object* v_unused_4023_; lean_object* v_unused_4024_; lean_object* v_unused_4025_; 
v_unused_4020_ = lean_ctor_get(v_code_3434_, 5);
lean_dec(v_unused_4020_);
v_unused_4021_ = lean_ctor_get(v_code_3434_, 4);
lean_dec(v_unused_4021_);
v_unused_4022_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_4022_);
v_unused_4023_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4023_);
v_unused_4024_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4024_);
v_unused_4025_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4025_);
v___x_4011_ = v_code_3434_;
v_isShared_4012_ = v_isSharedCheck_4019_;
goto v_resetjp_4010_;
}
else
{
lean_dec(v_code_3434_);
v___x_4011_ = lean_box(0);
v_isShared_4012_ = v_isSharedCheck_4019_;
goto v_resetjp_4010_;
}
v_resetjp_4010_:
{
lean_object* v___x_4014_; 
if (v_isShared_4012_ == 0)
{
lean_ctor_set(v___x_4011_, 5, v_a_3912_);
lean_ctor_set(v___x_4011_, 4, v___x_3910_);
lean_ctor_set(v___x_4011_, 3, v_fvarId_3909_);
lean_ctor_set(v___x_4011_, 0, v_fvarId_3907_);
v___x_4014_ = v___x_4011_;
goto v_reusejp_4013_;
}
else
{
lean_object* v_reuseFailAlloc_4018_; 
v_reuseFailAlloc_4018_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_4018_, 0, v_fvarId_3907_);
lean_ctor_set(v_reuseFailAlloc_4018_, 1, v_i_3901_);
lean_ctor_set(v_reuseFailAlloc_4018_, 2, v_offset_3902_);
lean_ctor_set(v_reuseFailAlloc_4018_, 3, v_fvarId_3909_);
lean_ctor_set(v_reuseFailAlloc_4018_, 4, v___x_3910_);
lean_ctor_set(v_reuseFailAlloc_4018_, 5, v_a_3912_);
v___x_4014_ = v_reuseFailAlloc_4018_;
goto v_reusejp_4013_;
}
v_reusejp_4013_:
{
lean_object* v___x_4016_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 0, v___x_4014_);
v___x_4016_ = v___x_3914_;
goto v_reusejp_4015_;
}
else
{
lean_object* v_reuseFailAlloc_4017_; 
v_reuseFailAlloc_4017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4017_, 0, v___x_4014_);
v___x_4016_ = v_reuseFailAlloc_4017_;
goto v_reusejp_4015_;
}
v_reusejp_4015_:
{
return v___x_4016_;
}
}
}
}
else
{
lean_object* v___x_4027_; 
lean_dec(v_a_3912_);
lean_dec_ref(v___x_3910_);
lean_dec(v_fvarId_3909_);
lean_dec(v_fvarId_3907_);
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 0, v_code_3434_);
v___x_4027_ = v___x_3914_;
goto v_reusejp_4026_;
}
else
{
lean_object* v_reuseFailAlloc_4028_; 
v_reuseFailAlloc_4028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4028_, 0, v_code_3434_);
v___x_4027_ = v_reuseFailAlloc_4028_;
goto v_reusejp_4026_;
}
v_reusejp_4026_:
{
return v___x_4027_;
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
lean_dec_ref(v___x_3910_);
lean_dec(v_fvarId_3909_);
lean_dec(v_fvarId_3907_);
lean_dec_ref_known(v_code_3434_, 6);
return v___x_3911_;
}
}
else
{
lean_object* v___x_4030_; 
lean_dec(v_fvarId_3907_);
lean_dec_ref_known(v_code_3434_, 6);
v___x_4030_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_4030_;
}
}
else
{
lean_object* v___x_4031_; 
lean_dec_ref_known(v_code_3434_, 6);
v___x_4031_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_4031_;
}
}
case 10:
{
lean_object* v_fvarId_4032_; lean_object* v_cidx_4033_; lean_object* v_k_4034_; lean_object* v___x_4035_; 
v_fvarId_4032_ = lean_ctor_get(v_code_3434_, 0);
v_cidx_4033_ = lean_ctor_get(v_code_3434_, 1);
v_k_4034_ = lean_ctor_get(v_code_3434_, 2);
lean_inc(v_fvarId_4032_);
v___x_4035_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_fvarId_4032_, v_t_3433_);
if (!lean_is_scalar(v___x_4035_))
{
lean_object* v_fvarId_4036_; lean_object* v___x_4037_; 
v_fvarId_4036_ = lean_ctor_get(v___x_4035_, 0);
lean_inc(v_fvarId_4036_);
lean_dec_ref_known(v___x_4035_, 1);
lean_inc_ref(v_k_4034_);
v___x_4037_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_4034_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_4037_) == 0)
{
lean_object* v_a_4038_; lean_object* v___x_4040_; uint8_t v_isShared_4041_; uint8_t v_isSharedCheck_4091_; 
v_a_4038_ = lean_ctor_get(v___x_4037_, 0);
v_isSharedCheck_4091_ = !lean_is_exclusive(v___x_4037_);
if (v_isSharedCheck_4091_ == 0)
{
v___x_4040_ = v___x_4037_;
v_isShared_4041_ = v_isSharedCheck_4091_;
goto v_resetjp_4039_;
}
else
{
lean_inc(v_a_4038_);
lean_dec(v___x_4037_);
v___x_4040_ = lean_box(0);
v_isShared_4041_ = v_isSharedCheck_4091_;
goto v_resetjp_4039_;
}
v_resetjp_4039_:
{
size_t v___x_4042_; size_t v___x_4043_; uint8_t v___x_4044_; 
v___x_4042_ = lean_ptr_addr(v_fvarId_4032_);
v___x_4043_ = lean_ptr_addr(v_fvarId_4036_);
v___x_4044_ = lean_usize_dec_eq(v___x_4042_, v___x_4043_);
if (v___x_4044_ == 0)
{
lean_object* v___x_4046_; uint8_t v_isShared_4047_; uint8_t v_isSharedCheck_4054_; 
lean_inc(v_cidx_4033_);
v_isSharedCheck_4054_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4054_ == 0)
{
lean_object* v_unused_4055_; lean_object* v_unused_4056_; lean_object* v_unused_4057_; 
v_unused_4055_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4055_);
v_unused_4056_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4056_);
v_unused_4057_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4057_);
v___x_4046_ = v_code_3434_;
v_isShared_4047_ = v_isSharedCheck_4054_;
goto v_resetjp_4045_;
}
else
{
lean_dec(v_code_3434_);
v___x_4046_ = lean_box(0);
v_isShared_4047_ = v_isSharedCheck_4054_;
goto v_resetjp_4045_;
}
v_resetjp_4045_:
{
lean_object* v___x_4049_; 
if (v_isShared_4047_ == 0)
{
lean_ctor_set(v___x_4046_, 2, v_a_4038_);
lean_ctor_set(v___x_4046_, 0, v_fvarId_4036_);
v___x_4049_ = v___x_4046_;
goto v_reusejp_4048_;
}
else
{
lean_object* v_reuseFailAlloc_4053_; 
v_reuseFailAlloc_4053_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4053_, 0, v_fvarId_4036_);
lean_ctor_set(v_reuseFailAlloc_4053_, 1, v_cidx_4033_);
lean_ctor_set(v_reuseFailAlloc_4053_, 2, v_a_4038_);
v___x_4049_ = v_reuseFailAlloc_4053_;
goto v_reusejp_4048_;
}
v_reusejp_4048_:
{
lean_object* v___x_4051_; 
if (v_isShared_4041_ == 0)
{
lean_ctor_set(v___x_4040_, 0, v___x_4049_);
v___x_4051_ = v___x_4040_;
goto v_reusejp_4050_;
}
else
{
lean_object* v_reuseFailAlloc_4052_; 
v_reuseFailAlloc_4052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4052_, 0, v___x_4049_);
v___x_4051_ = v_reuseFailAlloc_4052_;
goto v_reusejp_4050_;
}
v_reusejp_4050_:
{
return v___x_4051_;
}
}
}
}
else
{
uint8_t v___x_4058_; 
v___x_4058_ = lean_nat_dec_eq(v_cidx_4033_, v_cidx_4033_);
if (v___x_4058_ == 0)
{
lean_object* v___x_4060_; uint8_t v_isShared_4061_; uint8_t v_isSharedCheck_4068_; 
lean_inc(v_cidx_4033_);
v_isSharedCheck_4068_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4068_ == 0)
{
lean_object* v_unused_4069_; lean_object* v_unused_4070_; lean_object* v_unused_4071_; 
v_unused_4069_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4069_);
v_unused_4070_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4070_);
v_unused_4071_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4071_);
v___x_4060_ = v_code_3434_;
v_isShared_4061_ = v_isSharedCheck_4068_;
goto v_resetjp_4059_;
}
else
{
lean_dec(v_code_3434_);
v___x_4060_ = lean_box(0);
v_isShared_4061_ = v_isSharedCheck_4068_;
goto v_resetjp_4059_;
}
v_resetjp_4059_:
{
lean_object* v___x_4063_; 
if (v_isShared_4061_ == 0)
{
lean_ctor_set(v___x_4060_, 2, v_a_4038_);
lean_ctor_set(v___x_4060_, 0, v_fvarId_4036_);
v___x_4063_ = v___x_4060_;
goto v_reusejp_4062_;
}
else
{
lean_object* v_reuseFailAlloc_4067_; 
v_reuseFailAlloc_4067_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4067_, 0, v_fvarId_4036_);
lean_ctor_set(v_reuseFailAlloc_4067_, 1, v_cidx_4033_);
lean_ctor_set(v_reuseFailAlloc_4067_, 2, v_a_4038_);
v___x_4063_ = v_reuseFailAlloc_4067_;
goto v_reusejp_4062_;
}
v_reusejp_4062_:
{
lean_object* v___x_4065_; 
if (v_isShared_4041_ == 0)
{
lean_ctor_set(v___x_4040_, 0, v___x_4063_);
v___x_4065_ = v___x_4040_;
goto v_reusejp_4064_;
}
else
{
lean_object* v_reuseFailAlloc_4066_; 
v_reuseFailAlloc_4066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4066_, 0, v___x_4063_);
v___x_4065_ = v_reuseFailAlloc_4066_;
goto v_reusejp_4064_;
}
v_reusejp_4064_:
{
return v___x_4065_;
}
}
}
}
else
{
size_t v___x_4072_; size_t v___x_4073_; uint8_t v___x_4074_; 
v___x_4072_ = lean_ptr_addr(v_k_4034_);
v___x_4073_ = lean_ptr_addr(v_a_4038_);
v___x_4074_ = lean_usize_dec_eq(v___x_4072_, v___x_4073_);
if (v___x_4074_ == 0)
{
lean_object* v___x_4076_; uint8_t v_isShared_4077_; uint8_t v_isSharedCheck_4084_; 
lean_inc(v_cidx_4033_);
v_isSharedCheck_4084_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4084_ == 0)
{
lean_object* v_unused_4085_; lean_object* v_unused_4086_; lean_object* v_unused_4087_; 
v_unused_4085_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4085_);
v_unused_4086_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4086_);
v_unused_4087_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4087_);
v___x_4076_ = v_code_3434_;
v_isShared_4077_ = v_isSharedCheck_4084_;
goto v_resetjp_4075_;
}
else
{
lean_dec(v_code_3434_);
v___x_4076_ = lean_box(0);
v_isShared_4077_ = v_isSharedCheck_4084_;
goto v_resetjp_4075_;
}
v_resetjp_4075_:
{
lean_object* v___x_4079_; 
if (v_isShared_4077_ == 0)
{
lean_ctor_set(v___x_4076_, 2, v_a_4038_);
lean_ctor_set(v___x_4076_, 0, v_fvarId_4036_);
v___x_4079_ = v___x_4076_;
goto v_reusejp_4078_;
}
else
{
lean_object* v_reuseFailAlloc_4083_; 
v_reuseFailAlloc_4083_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4083_, 0, v_fvarId_4036_);
lean_ctor_set(v_reuseFailAlloc_4083_, 1, v_cidx_4033_);
lean_ctor_set(v_reuseFailAlloc_4083_, 2, v_a_4038_);
v___x_4079_ = v_reuseFailAlloc_4083_;
goto v_reusejp_4078_;
}
v_reusejp_4078_:
{
lean_object* v___x_4081_; 
if (v_isShared_4041_ == 0)
{
lean_ctor_set(v___x_4040_, 0, v___x_4079_);
v___x_4081_ = v___x_4040_;
goto v_reusejp_4080_;
}
else
{
lean_object* v_reuseFailAlloc_4082_; 
v_reuseFailAlloc_4082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4082_, 0, v___x_4079_);
v___x_4081_ = v_reuseFailAlloc_4082_;
goto v_reusejp_4080_;
}
v_reusejp_4080_:
{
return v___x_4081_;
}
}
}
}
else
{
lean_object* v___x_4089_; 
lean_dec(v_a_4038_);
lean_dec(v_fvarId_4036_);
if (v_isShared_4041_ == 0)
{
lean_ctor_set(v___x_4040_, 0, v_code_3434_);
v___x_4089_ = v___x_4040_;
goto v_reusejp_4088_;
}
else
{
lean_object* v_reuseFailAlloc_4090_; 
v_reuseFailAlloc_4090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4090_, 0, v_code_3434_);
v___x_4089_ = v_reuseFailAlloc_4090_;
goto v_reusejp_4088_;
}
v_reusejp_4088_:
{
return v___x_4089_;
}
}
}
}
}
}
else
{
lean_dec(v_fvarId_4036_);
lean_dec_ref_known(v_code_3434_, 3);
return v___x_4037_;
}
}
else
{
lean_object* v___x_4092_; 
lean_dec_ref_known(v_code_3434_, 3);
v___x_4092_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_4092_;
}
}
case 11:
{
lean_object* v_fvarId_4093_; lean_object* v_n_4094_; uint8_t v_check_4095_; uint8_t v_persistent_4096_; lean_object* v_k_4097_; lean_object* v___x_4098_; 
v_fvarId_4093_ = lean_ctor_get(v_code_3434_, 0);
v_n_4094_ = lean_ctor_get(v_code_3434_, 1);
v_check_4095_ = lean_ctor_get_uint8(v_code_3434_, sizeof(void*)*3);
v_persistent_4096_ = lean_ctor_get_uint8(v_code_3434_, sizeof(void*)*3 + 1);
v_k_4097_ = lean_ctor_get(v_code_3434_, 2);
lean_inc(v_fvarId_4093_);
v___x_4098_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_fvarId_4093_, v_t_3433_);
if (!lean_is_scalar(v___x_4098_))
{
lean_object* v_fvarId_4099_; lean_object* v___x_4100_; 
v_fvarId_4099_ = lean_ctor_get(v___x_4098_, 0);
lean_inc(v_fvarId_4099_);
lean_dec_ref_known(v___x_4098_, 1);
lean_inc_ref(v_k_4097_);
v___x_4100_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_4097_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_4100_) == 0)
{
lean_object* v_a_4101_; lean_object* v___x_4103_; uint8_t v_isShared_4104_; uint8_t v_isSharedCheck_4154_; 
v_a_4101_ = lean_ctor_get(v___x_4100_, 0);
v_isSharedCheck_4154_ = !lean_is_exclusive(v___x_4100_);
if (v_isSharedCheck_4154_ == 0)
{
v___x_4103_ = v___x_4100_;
v_isShared_4104_ = v_isSharedCheck_4154_;
goto v_resetjp_4102_;
}
else
{
lean_inc(v_a_4101_);
lean_dec(v___x_4100_);
v___x_4103_ = lean_box(0);
v_isShared_4104_ = v_isSharedCheck_4154_;
goto v_resetjp_4102_;
}
v_resetjp_4102_:
{
size_t v___x_4105_; size_t v___x_4106_; uint8_t v___x_4107_; 
v___x_4105_ = lean_ptr_addr(v_fvarId_4093_);
v___x_4106_ = lean_ptr_addr(v_fvarId_4099_);
v___x_4107_ = lean_usize_dec_eq(v___x_4105_, v___x_4106_);
if (v___x_4107_ == 0)
{
lean_object* v___x_4109_; uint8_t v_isShared_4110_; uint8_t v_isSharedCheck_4117_; 
lean_inc(v_n_4094_);
v_isSharedCheck_4117_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4117_ == 0)
{
lean_object* v_unused_4118_; lean_object* v_unused_4119_; lean_object* v_unused_4120_; 
v_unused_4118_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4118_);
v_unused_4119_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4119_);
v_unused_4120_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4120_);
v___x_4109_ = v_code_3434_;
v_isShared_4110_ = v_isSharedCheck_4117_;
goto v_resetjp_4108_;
}
else
{
lean_dec(v_code_3434_);
v___x_4109_ = lean_box(0);
v_isShared_4110_ = v_isSharedCheck_4117_;
goto v_resetjp_4108_;
}
v_resetjp_4108_:
{
lean_object* v___x_4112_; 
if (v_isShared_4110_ == 0)
{
lean_ctor_set(v___x_4109_, 2, v_a_4101_);
lean_ctor_set(v___x_4109_, 0, v_fvarId_4099_);
v___x_4112_ = v___x_4109_;
goto v_reusejp_4111_;
}
else
{
lean_object* v_reuseFailAlloc_4116_; 
v_reuseFailAlloc_4116_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_4116_, 0, v_fvarId_4099_);
lean_ctor_set(v_reuseFailAlloc_4116_, 1, v_n_4094_);
lean_ctor_set(v_reuseFailAlloc_4116_, 2, v_a_4101_);
lean_ctor_set_uint8(v_reuseFailAlloc_4116_, sizeof(void*)*3, v_check_4095_);
lean_ctor_set_uint8(v_reuseFailAlloc_4116_, sizeof(void*)*3 + 1, v_persistent_4096_);
v___x_4112_ = v_reuseFailAlloc_4116_;
goto v_reusejp_4111_;
}
v_reusejp_4111_:
{
lean_object* v___x_4114_; 
if (v_isShared_4104_ == 0)
{
lean_ctor_set(v___x_4103_, 0, v___x_4112_);
v___x_4114_ = v___x_4103_;
goto v_reusejp_4113_;
}
else
{
lean_object* v_reuseFailAlloc_4115_; 
v_reuseFailAlloc_4115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4115_, 0, v___x_4112_);
v___x_4114_ = v_reuseFailAlloc_4115_;
goto v_reusejp_4113_;
}
v_reusejp_4113_:
{
return v___x_4114_;
}
}
}
}
else
{
uint8_t v___x_4121_; 
v___x_4121_ = lean_nat_dec_eq(v_n_4094_, v_n_4094_);
if (v___x_4121_ == 0)
{
lean_object* v___x_4123_; uint8_t v_isShared_4124_; uint8_t v_isSharedCheck_4131_; 
lean_inc(v_n_4094_);
v_isSharedCheck_4131_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4131_ == 0)
{
lean_object* v_unused_4132_; lean_object* v_unused_4133_; lean_object* v_unused_4134_; 
v_unused_4132_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4132_);
v_unused_4133_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4133_);
v_unused_4134_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4134_);
v___x_4123_ = v_code_3434_;
v_isShared_4124_ = v_isSharedCheck_4131_;
goto v_resetjp_4122_;
}
else
{
lean_dec(v_code_3434_);
v___x_4123_ = lean_box(0);
v_isShared_4124_ = v_isSharedCheck_4131_;
goto v_resetjp_4122_;
}
v_resetjp_4122_:
{
lean_object* v___x_4126_; 
if (v_isShared_4124_ == 0)
{
lean_ctor_set(v___x_4123_, 2, v_a_4101_);
lean_ctor_set(v___x_4123_, 0, v_fvarId_4099_);
v___x_4126_ = v___x_4123_;
goto v_reusejp_4125_;
}
else
{
lean_object* v_reuseFailAlloc_4130_; 
v_reuseFailAlloc_4130_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_4130_, 0, v_fvarId_4099_);
lean_ctor_set(v_reuseFailAlloc_4130_, 1, v_n_4094_);
lean_ctor_set(v_reuseFailAlloc_4130_, 2, v_a_4101_);
lean_ctor_set_uint8(v_reuseFailAlloc_4130_, sizeof(void*)*3, v_check_4095_);
lean_ctor_set_uint8(v_reuseFailAlloc_4130_, sizeof(void*)*3 + 1, v_persistent_4096_);
v___x_4126_ = v_reuseFailAlloc_4130_;
goto v_reusejp_4125_;
}
v_reusejp_4125_:
{
lean_object* v___x_4128_; 
if (v_isShared_4104_ == 0)
{
lean_ctor_set(v___x_4103_, 0, v___x_4126_);
v___x_4128_ = v___x_4103_;
goto v_reusejp_4127_;
}
else
{
lean_object* v_reuseFailAlloc_4129_; 
v_reuseFailAlloc_4129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4129_, 0, v___x_4126_);
v___x_4128_ = v_reuseFailAlloc_4129_;
goto v_reusejp_4127_;
}
v_reusejp_4127_:
{
return v___x_4128_;
}
}
}
}
else
{
size_t v___x_4135_; size_t v___x_4136_; uint8_t v___x_4137_; 
v___x_4135_ = lean_ptr_addr(v_k_4097_);
v___x_4136_ = lean_ptr_addr(v_a_4101_);
v___x_4137_ = lean_usize_dec_eq(v___x_4135_, v___x_4136_);
if (v___x_4137_ == 0)
{
lean_object* v___x_4139_; uint8_t v_isShared_4140_; uint8_t v_isSharedCheck_4147_; 
lean_inc(v_n_4094_);
v_isSharedCheck_4147_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4147_ == 0)
{
lean_object* v_unused_4148_; lean_object* v_unused_4149_; lean_object* v_unused_4150_; 
v_unused_4148_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4148_);
v_unused_4149_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4149_);
v_unused_4150_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4150_);
v___x_4139_ = v_code_3434_;
v_isShared_4140_ = v_isSharedCheck_4147_;
goto v_resetjp_4138_;
}
else
{
lean_dec(v_code_3434_);
v___x_4139_ = lean_box(0);
v_isShared_4140_ = v_isSharedCheck_4147_;
goto v_resetjp_4138_;
}
v_resetjp_4138_:
{
lean_object* v___x_4142_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 2, v_a_4101_);
lean_ctor_set(v___x_4139_, 0, v_fvarId_4099_);
v___x_4142_ = v___x_4139_;
goto v_reusejp_4141_;
}
else
{
lean_object* v_reuseFailAlloc_4146_; 
v_reuseFailAlloc_4146_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_4146_, 0, v_fvarId_4099_);
lean_ctor_set(v_reuseFailAlloc_4146_, 1, v_n_4094_);
lean_ctor_set(v_reuseFailAlloc_4146_, 2, v_a_4101_);
lean_ctor_set_uint8(v_reuseFailAlloc_4146_, sizeof(void*)*3, v_check_4095_);
lean_ctor_set_uint8(v_reuseFailAlloc_4146_, sizeof(void*)*3 + 1, v_persistent_4096_);
v___x_4142_ = v_reuseFailAlloc_4146_;
goto v_reusejp_4141_;
}
v_reusejp_4141_:
{
lean_object* v___x_4144_; 
if (v_isShared_4104_ == 0)
{
lean_ctor_set(v___x_4103_, 0, v___x_4142_);
v___x_4144_ = v___x_4103_;
goto v_reusejp_4143_;
}
else
{
lean_object* v_reuseFailAlloc_4145_; 
v_reuseFailAlloc_4145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4145_, 0, v___x_4142_);
v___x_4144_ = v_reuseFailAlloc_4145_;
goto v_reusejp_4143_;
}
v_reusejp_4143_:
{
return v___x_4144_;
}
}
}
}
else
{
lean_object* v___x_4152_; 
lean_dec(v_a_4101_);
lean_dec(v_fvarId_4099_);
if (v_isShared_4104_ == 0)
{
lean_ctor_set(v___x_4103_, 0, v_code_3434_);
v___x_4152_ = v___x_4103_;
goto v_reusejp_4151_;
}
else
{
lean_object* v_reuseFailAlloc_4153_; 
v_reuseFailAlloc_4153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4153_, 0, v_code_3434_);
v___x_4152_ = v_reuseFailAlloc_4153_;
goto v_reusejp_4151_;
}
v_reusejp_4151_:
{
return v___x_4152_;
}
}
}
}
}
}
else
{
lean_dec(v_fvarId_4099_);
lean_dec_ref_known(v_code_3434_, 3);
return v___x_4100_;
}
}
else
{
lean_object* v___x_4155_; 
lean_dec_ref_known(v_code_3434_, 3);
v___x_4155_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_4155_;
}
}
case 12:
{
lean_object* v_fvarId_4156_; lean_object* v_n_4157_; uint8_t v_check_4158_; uint8_t v_persistent_4159_; lean_object* v_objs_x3f_4160_; lean_object* v_k_4161_; lean_object* v___x_4162_; 
v_fvarId_4156_ = lean_ctor_get(v_code_3434_, 0);
v_n_4157_ = lean_ctor_get(v_code_3434_, 1);
v_check_4158_ = lean_ctor_get_uint8(v_code_3434_, sizeof(void*)*4);
v_persistent_4159_ = lean_ctor_get_uint8(v_code_3434_, sizeof(void*)*4 + 1);
v_objs_x3f_4160_ = lean_ctor_get(v_code_3434_, 2);
v_k_4161_ = lean_ctor_get(v_code_3434_, 3);
lean_inc(v_fvarId_4156_);
v___x_4162_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_fvarId_4156_, v_t_3433_);
if (!lean_is_scalar(v___x_4162_))
{
lean_object* v_fvarId_4163_; lean_object* v___x_4164_; 
v_fvarId_4163_ = lean_ctor_get(v___x_4162_, 0);
lean_inc(v_fvarId_4163_);
lean_dec_ref_known(v___x_4162_, 1);
lean_inc_ref(v_k_4161_);
v___x_4164_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_4161_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_4164_) == 0)
{
lean_object* v_a_4165_; lean_object* v___x_4167_; uint8_t v_isShared_4168_; uint8_t v_isSharedCheck_4238_; 
v_a_4165_ = lean_ctor_get(v___x_4164_, 0);
v_isSharedCheck_4238_ = !lean_is_exclusive(v___x_4164_);
if (v_isSharedCheck_4238_ == 0)
{
v___x_4167_ = v___x_4164_;
v_isShared_4168_ = v_isSharedCheck_4238_;
goto v_resetjp_4166_;
}
else
{
lean_inc(v_a_4165_);
lean_dec(v___x_4164_);
v___x_4167_ = lean_box(0);
v_isShared_4168_ = v_isSharedCheck_4238_;
goto v_resetjp_4166_;
}
v_resetjp_4166_:
{
size_t v___x_4169_; size_t v___x_4170_; uint8_t v___x_4171_; 
v___x_4169_ = lean_ptr_addr(v_fvarId_4156_);
v___x_4170_ = lean_ptr_addr(v_fvarId_4163_);
v___x_4171_ = lean_usize_dec_eq(v___x_4169_, v___x_4170_);
if (v___x_4171_ == 0)
{
lean_object* v___x_4173_; uint8_t v_isShared_4174_; uint8_t v_isSharedCheck_4181_; 
lean_inc(v_objs_x3f_4160_);
lean_inc(v_n_4157_);
v_isSharedCheck_4181_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4181_ == 0)
{
lean_object* v_unused_4182_; lean_object* v_unused_4183_; lean_object* v_unused_4184_; lean_object* v_unused_4185_; 
v_unused_4182_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_4182_);
v_unused_4183_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4183_);
v_unused_4184_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4184_);
v_unused_4185_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4185_);
v___x_4173_ = v_code_3434_;
v_isShared_4174_ = v_isSharedCheck_4181_;
goto v_resetjp_4172_;
}
else
{
lean_dec(v_code_3434_);
v___x_4173_ = lean_box(0);
v_isShared_4174_ = v_isSharedCheck_4181_;
goto v_resetjp_4172_;
}
v_resetjp_4172_:
{
lean_object* v___x_4176_; 
if (v_isShared_4174_ == 0)
{
lean_ctor_set(v___x_4173_, 3, v_a_4165_);
lean_ctor_set(v___x_4173_, 0, v_fvarId_4163_);
v___x_4176_ = v___x_4173_;
goto v_reusejp_4175_;
}
else
{
lean_object* v_reuseFailAlloc_4180_; 
v_reuseFailAlloc_4180_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4180_, 0, v_fvarId_4163_);
lean_ctor_set(v_reuseFailAlloc_4180_, 1, v_n_4157_);
lean_ctor_set(v_reuseFailAlloc_4180_, 2, v_objs_x3f_4160_);
lean_ctor_set(v_reuseFailAlloc_4180_, 3, v_a_4165_);
lean_ctor_set_uint8(v_reuseFailAlloc_4180_, sizeof(void*)*4, v_check_4158_);
lean_ctor_set_uint8(v_reuseFailAlloc_4180_, sizeof(void*)*4 + 1, v_persistent_4159_);
v___x_4176_ = v_reuseFailAlloc_4180_;
goto v_reusejp_4175_;
}
v_reusejp_4175_:
{
lean_object* v___x_4178_; 
if (v_isShared_4168_ == 0)
{
lean_ctor_set(v___x_4167_, 0, v___x_4176_);
v___x_4178_ = v___x_4167_;
goto v_reusejp_4177_;
}
else
{
lean_object* v_reuseFailAlloc_4179_; 
v_reuseFailAlloc_4179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4179_, 0, v___x_4176_);
v___x_4178_ = v_reuseFailAlloc_4179_;
goto v_reusejp_4177_;
}
v_reusejp_4177_:
{
return v___x_4178_;
}
}
}
}
else
{
uint8_t v___x_4186_; 
v___x_4186_ = lean_nat_dec_eq(v_n_4157_, v_n_4157_);
if (v___x_4186_ == 0)
{
lean_object* v___x_4188_; uint8_t v_isShared_4189_; uint8_t v_isSharedCheck_4196_; 
lean_inc(v_objs_x3f_4160_);
lean_inc(v_n_4157_);
v_isSharedCheck_4196_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4196_ == 0)
{
lean_object* v_unused_4197_; lean_object* v_unused_4198_; lean_object* v_unused_4199_; lean_object* v_unused_4200_; 
v_unused_4197_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_4197_);
v_unused_4198_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4198_);
v_unused_4199_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4199_);
v_unused_4200_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4200_);
v___x_4188_ = v_code_3434_;
v_isShared_4189_ = v_isSharedCheck_4196_;
goto v_resetjp_4187_;
}
else
{
lean_dec(v_code_3434_);
v___x_4188_ = lean_box(0);
v_isShared_4189_ = v_isSharedCheck_4196_;
goto v_resetjp_4187_;
}
v_resetjp_4187_:
{
lean_object* v___x_4191_; 
if (v_isShared_4189_ == 0)
{
lean_ctor_set(v___x_4188_, 3, v_a_4165_);
lean_ctor_set(v___x_4188_, 0, v_fvarId_4163_);
v___x_4191_ = v___x_4188_;
goto v_reusejp_4190_;
}
else
{
lean_object* v_reuseFailAlloc_4195_; 
v_reuseFailAlloc_4195_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4195_, 0, v_fvarId_4163_);
lean_ctor_set(v_reuseFailAlloc_4195_, 1, v_n_4157_);
lean_ctor_set(v_reuseFailAlloc_4195_, 2, v_objs_x3f_4160_);
lean_ctor_set(v_reuseFailAlloc_4195_, 3, v_a_4165_);
lean_ctor_set_uint8(v_reuseFailAlloc_4195_, sizeof(void*)*4, v_check_4158_);
lean_ctor_set_uint8(v_reuseFailAlloc_4195_, sizeof(void*)*4 + 1, v_persistent_4159_);
v___x_4191_ = v_reuseFailAlloc_4195_;
goto v_reusejp_4190_;
}
v_reusejp_4190_:
{
lean_object* v___x_4193_; 
if (v_isShared_4168_ == 0)
{
lean_ctor_set(v___x_4167_, 0, v___x_4191_);
v___x_4193_ = v___x_4167_;
goto v_reusejp_4192_;
}
else
{
lean_object* v_reuseFailAlloc_4194_; 
v_reuseFailAlloc_4194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4194_, 0, v___x_4191_);
v___x_4193_ = v_reuseFailAlloc_4194_;
goto v_reusejp_4192_;
}
v_reusejp_4192_:
{
return v___x_4193_;
}
}
}
}
else
{
size_t v___x_4201_; size_t v___x_4202_; uint8_t v___x_4203_; 
v___x_4201_ = lean_ptr_addr(v_objs_x3f_4160_);
v___x_4202_ = lean_ptr_addr(v_objs_x3f_4160_);
v___x_4203_ = lean_usize_dec_eq(v___x_4201_, v___x_4202_);
if (v___x_4203_ == 0)
{
lean_object* v___x_4205_; uint8_t v_isShared_4206_; uint8_t v_isSharedCheck_4213_; 
lean_inc(v_objs_x3f_4160_);
lean_inc(v_n_4157_);
v_isSharedCheck_4213_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4213_ == 0)
{
lean_object* v_unused_4214_; lean_object* v_unused_4215_; lean_object* v_unused_4216_; lean_object* v_unused_4217_; 
v_unused_4214_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_4214_);
v_unused_4215_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4215_);
v_unused_4216_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4216_);
v_unused_4217_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4217_);
v___x_4205_ = v_code_3434_;
v_isShared_4206_ = v_isSharedCheck_4213_;
goto v_resetjp_4204_;
}
else
{
lean_dec(v_code_3434_);
v___x_4205_ = lean_box(0);
v_isShared_4206_ = v_isSharedCheck_4213_;
goto v_resetjp_4204_;
}
v_resetjp_4204_:
{
lean_object* v___x_4208_; 
if (v_isShared_4206_ == 0)
{
lean_ctor_set(v___x_4205_, 3, v_a_4165_);
lean_ctor_set(v___x_4205_, 0, v_fvarId_4163_);
v___x_4208_ = v___x_4205_;
goto v_reusejp_4207_;
}
else
{
lean_object* v_reuseFailAlloc_4212_; 
v_reuseFailAlloc_4212_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4212_, 0, v_fvarId_4163_);
lean_ctor_set(v_reuseFailAlloc_4212_, 1, v_n_4157_);
lean_ctor_set(v_reuseFailAlloc_4212_, 2, v_objs_x3f_4160_);
lean_ctor_set(v_reuseFailAlloc_4212_, 3, v_a_4165_);
lean_ctor_set_uint8(v_reuseFailAlloc_4212_, sizeof(void*)*4, v_check_4158_);
lean_ctor_set_uint8(v_reuseFailAlloc_4212_, sizeof(void*)*4 + 1, v_persistent_4159_);
v___x_4208_ = v_reuseFailAlloc_4212_;
goto v_reusejp_4207_;
}
v_reusejp_4207_:
{
lean_object* v___x_4210_; 
if (v_isShared_4168_ == 0)
{
lean_ctor_set(v___x_4167_, 0, v___x_4208_);
v___x_4210_ = v___x_4167_;
goto v_reusejp_4209_;
}
else
{
lean_object* v_reuseFailAlloc_4211_; 
v_reuseFailAlloc_4211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4211_, 0, v___x_4208_);
v___x_4210_ = v_reuseFailAlloc_4211_;
goto v_reusejp_4209_;
}
v_reusejp_4209_:
{
return v___x_4210_;
}
}
}
}
else
{
size_t v___x_4218_; size_t v___x_4219_; uint8_t v___x_4220_; 
v___x_4218_ = lean_ptr_addr(v_k_4161_);
v___x_4219_ = lean_ptr_addr(v_a_4165_);
v___x_4220_ = lean_usize_dec_eq(v___x_4218_, v___x_4219_);
if (v___x_4220_ == 0)
{
lean_object* v___x_4222_; uint8_t v_isShared_4223_; uint8_t v_isSharedCheck_4230_; 
lean_inc(v_objs_x3f_4160_);
lean_inc(v_n_4157_);
v_isSharedCheck_4230_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4230_ == 0)
{
lean_object* v_unused_4231_; lean_object* v_unused_4232_; lean_object* v_unused_4233_; lean_object* v_unused_4234_; 
v_unused_4231_ = lean_ctor_get(v_code_3434_, 3);
lean_dec(v_unused_4231_);
v_unused_4232_ = lean_ctor_get(v_code_3434_, 2);
lean_dec(v_unused_4232_);
v_unused_4233_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4233_);
v_unused_4234_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4234_);
v___x_4222_ = v_code_3434_;
v_isShared_4223_ = v_isSharedCheck_4230_;
goto v_resetjp_4221_;
}
else
{
lean_dec(v_code_3434_);
v___x_4222_ = lean_box(0);
v_isShared_4223_ = v_isSharedCheck_4230_;
goto v_resetjp_4221_;
}
v_resetjp_4221_:
{
lean_object* v___x_4225_; 
if (v_isShared_4223_ == 0)
{
lean_ctor_set(v___x_4222_, 3, v_a_4165_);
lean_ctor_set(v___x_4222_, 0, v_fvarId_4163_);
v___x_4225_ = v___x_4222_;
goto v_reusejp_4224_;
}
else
{
lean_object* v_reuseFailAlloc_4229_; 
v_reuseFailAlloc_4229_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4229_, 0, v_fvarId_4163_);
lean_ctor_set(v_reuseFailAlloc_4229_, 1, v_n_4157_);
lean_ctor_set(v_reuseFailAlloc_4229_, 2, v_objs_x3f_4160_);
lean_ctor_set(v_reuseFailAlloc_4229_, 3, v_a_4165_);
lean_ctor_set_uint8(v_reuseFailAlloc_4229_, sizeof(void*)*4, v_check_4158_);
lean_ctor_set_uint8(v_reuseFailAlloc_4229_, sizeof(void*)*4 + 1, v_persistent_4159_);
v___x_4225_ = v_reuseFailAlloc_4229_;
goto v_reusejp_4224_;
}
v_reusejp_4224_:
{
lean_object* v___x_4227_; 
if (v_isShared_4168_ == 0)
{
lean_ctor_set(v___x_4167_, 0, v___x_4225_);
v___x_4227_ = v___x_4167_;
goto v_reusejp_4226_;
}
else
{
lean_object* v_reuseFailAlloc_4228_; 
v_reuseFailAlloc_4228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4228_, 0, v___x_4225_);
v___x_4227_ = v_reuseFailAlloc_4228_;
goto v_reusejp_4226_;
}
v_reusejp_4226_:
{
return v___x_4227_;
}
}
}
}
else
{
lean_object* v___x_4236_; 
lean_dec(v_a_4165_);
lean_dec(v_fvarId_4163_);
if (v_isShared_4168_ == 0)
{
lean_ctor_set(v___x_4167_, 0, v_code_3434_);
v___x_4236_ = v___x_4167_;
goto v_reusejp_4235_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v_code_3434_);
v___x_4236_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4235_;
}
v_reusejp_4235_:
{
return v___x_4236_;
}
}
}
}
}
}
}
else
{
lean_dec(v_fvarId_4163_);
lean_dec_ref_known(v_code_3434_, 4);
return v___x_4164_;
}
}
else
{
lean_object* v___x_4239_; 
lean_dec_ref_known(v_code_3434_, 4);
v___x_4239_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_4239_;
}
}
case 13:
{
lean_object* v_fvarId_4240_; lean_object* v_k_4241_; lean_object* v___x_4242_; 
v_fvarId_4240_ = lean_ctor_get(v_code_3434_, 0);
v_k_4241_ = lean_ctor_get(v_code_3434_, 1);
lean_inc(v_fvarId_4240_);
v___x_4242_ = l_Lean_Compiler_LCNF_normFVarImp___redArg(v_a_3435_, v_fvarId_4240_, v_t_3433_);
if (!lean_is_scalar(v___x_4242_))
{
lean_object* v_fvarId_4243_; lean_object* v___x_4244_; 
v_fvarId_4243_ = lean_ctor_get(v___x_4242_, 0);
lean_inc(v_fvarId_4243_);
lean_dec_ref_known(v___x_4242_, 1);
lean_inc_ref(v_k_4241_);
v___x_4244_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_4241_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_4244_) == 0)
{
lean_object* v_a_4245_; lean_object* v___x_4247_; uint8_t v_isShared_4248_; uint8_t v_isSharedCheck_4282_; 
v_a_4245_ = lean_ctor_get(v___x_4244_, 0);
v_isSharedCheck_4282_ = !lean_is_exclusive(v___x_4244_);
if (v_isSharedCheck_4282_ == 0)
{
v___x_4247_ = v___x_4244_;
v_isShared_4248_ = v_isSharedCheck_4282_;
goto v_resetjp_4246_;
}
else
{
lean_inc(v_a_4245_);
lean_dec(v___x_4244_);
v___x_4247_ = lean_box(0);
v_isShared_4248_ = v_isSharedCheck_4282_;
goto v_resetjp_4246_;
}
v_resetjp_4246_:
{
size_t v___x_4249_; size_t v___x_4250_; uint8_t v___x_4251_; 
v___x_4249_ = lean_ptr_addr(v_fvarId_4240_);
v___x_4250_ = lean_ptr_addr(v_fvarId_4243_);
v___x_4251_ = lean_usize_dec_eq(v___x_4249_, v___x_4250_);
if (v___x_4251_ == 0)
{
lean_object* v___x_4253_; uint8_t v_isShared_4254_; uint8_t v_isSharedCheck_4261_; 
v_isSharedCheck_4261_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4261_ == 0)
{
lean_object* v_unused_4262_; lean_object* v_unused_4263_; 
v_unused_4262_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4262_);
v_unused_4263_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4263_);
v___x_4253_ = v_code_3434_;
v_isShared_4254_ = v_isSharedCheck_4261_;
goto v_resetjp_4252_;
}
else
{
lean_dec(v_code_3434_);
v___x_4253_ = lean_box(0);
v_isShared_4254_ = v_isSharedCheck_4261_;
goto v_resetjp_4252_;
}
v_resetjp_4252_:
{
lean_object* v___x_4256_; 
if (v_isShared_4254_ == 0)
{
lean_ctor_set(v___x_4253_, 1, v_a_4245_);
lean_ctor_set(v___x_4253_, 0, v_fvarId_4243_);
v___x_4256_ = v___x_4253_;
goto v_reusejp_4255_;
}
else
{
lean_object* v_reuseFailAlloc_4260_; 
v_reuseFailAlloc_4260_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4260_, 0, v_fvarId_4243_);
lean_ctor_set(v_reuseFailAlloc_4260_, 1, v_a_4245_);
v___x_4256_ = v_reuseFailAlloc_4260_;
goto v_reusejp_4255_;
}
v_reusejp_4255_:
{
lean_object* v___x_4258_; 
if (v_isShared_4248_ == 0)
{
lean_ctor_set(v___x_4247_, 0, v___x_4256_);
v___x_4258_ = v___x_4247_;
goto v_reusejp_4257_;
}
else
{
lean_object* v_reuseFailAlloc_4259_; 
v_reuseFailAlloc_4259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4259_, 0, v___x_4256_);
v___x_4258_ = v_reuseFailAlloc_4259_;
goto v_reusejp_4257_;
}
v_reusejp_4257_:
{
return v___x_4258_;
}
}
}
}
else
{
size_t v___x_4264_; size_t v___x_4265_; uint8_t v___x_4266_; 
v___x_4264_ = lean_ptr_addr(v_k_4241_);
v___x_4265_ = lean_ptr_addr(v_a_4245_);
v___x_4266_ = lean_usize_dec_eq(v___x_4264_, v___x_4265_);
if (v___x_4266_ == 0)
{
lean_object* v___x_4268_; uint8_t v_isShared_4269_; uint8_t v_isSharedCheck_4276_; 
v_isSharedCheck_4276_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4276_ == 0)
{
lean_object* v_unused_4277_; lean_object* v_unused_4278_; 
v_unused_4277_ = lean_ctor_get(v_code_3434_, 1);
lean_dec(v_unused_4277_);
v_unused_4278_ = lean_ctor_get(v_code_3434_, 0);
lean_dec(v_unused_4278_);
v___x_4268_ = v_code_3434_;
v_isShared_4269_ = v_isSharedCheck_4276_;
goto v_resetjp_4267_;
}
else
{
lean_dec(v_code_3434_);
v___x_4268_ = lean_box(0);
v_isShared_4269_ = v_isSharedCheck_4276_;
goto v_resetjp_4267_;
}
v_resetjp_4267_:
{
lean_object* v___x_4271_; 
if (v_isShared_4269_ == 0)
{
lean_ctor_set(v___x_4268_, 1, v_a_4245_);
lean_ctor_set(v___x_4268_, 0, v_fvarId_4243_);
v___x_4271_ = v___x_4268_;
goto v_reusejp_4270_;
}
else
{
lean_object* v_reuseFailAlloc_4275_; 
v_reuseFailAlloc_4275_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4275_, 0, v_fvarId_4243_);
lean_ctor_set(v_reuseFailAlloc_4275_, 1, v_a_4245_);
v___x_4271_ = v_reuseFailAlloc_4275_;
goto v_reusejp_4270_;
}
v_reusejp_4270_:
{
lean_object* v___x_4273_; 
if (v_isShared_4248_ == 0)
{
lean_ctor_set(v___x_4247_, 0, v___x_4271_);
v___x_4273_ = v___x_4247_;
goto v_reusejp_4272_;
}
else
{
lean_object* v_reuseFailAlloc_4274_; 
v_reuseFailAlloc_4274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4274_, 0, v___x_4271_);
v___x_4273_ = v_reuseFailAlloc_4274_;
goto v_reusejp_4272_;
}
v_reusejp_4272_:
{
return v___x_4273_;
}
}
}
}
else
{
lean_object* v___x_4280_; 
lean_dec(v_a_4245_);
lean_dec(v_fvarId_4243_);
if (v_isShared_4248_ == 0)
{
lean_ctor_set(v___x_4247_, 0, v_code_3434_);
v___x_4280_ = v___x_4247_;
goto v_reusejp_4279_;
}
else
{
lean_object* v_reuseFailAlloc_4281_; 
v_reuseFailAlloc_4281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4281_, 0, v_code_3434_);
v___x_4280_ = v_reuseFailAlloc_4281_;
goto v_reusejp_4279_;
}
v_reusejp_4279_:
{
return v___x_4280_;
}
}
}
}
}
else
{
lean_dec(v_fvarId_4243_);
lean_dec_ref_known(v_code_3434_, 2);
return v___x_4244_;
}
}
else
{
lean_object* v___x_4283_; 
lean_dec_ref_known(v_code_3434_, 2);
v___x_4283_ = l_Lean_Compiler_LCNF_mkReturnErased(v_pu_3432_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
return v___x_4283_;
}
}
case 14:
{
lean_object* v_results_4284_; lean_object* v_fn_4285_; lean_object* v_args_4286_; lean_object* v_k_4287_; lean_object* v___x_4289_; uint8_t v_isShared_4290_; uint8_t v_isSharedCheck_4323_; 
v_results_4284_ = lean_ctor_get(v_code_3434_, 0);
v_fn_4285_ = lean_ctor_get(v_code_3434_, 1);
v_args_4286_ = lean_ctor_get(v_code_3434_, 2);
v_k_4287_ = lean_ctor_get(v_code_3434_, 3);
v_isSharedCheck_4323_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4323_ == 0)
{
v___x_4289_ = v_code_3434_;
v_isShared_4290_ = v_isSharedCheck_4323_;
goto v_resetjp_4288_;
}
else
{
lean_inc(v_k_4287_);
lean_inc(v_args_4286_);
lean_inc(v_fn_4285_);
lean_inc(v_results_4284_);
lean_dec(v_code_3434_);
v___x_4289_ = lean_box(0);
v_isShared_4290_ = v_isSharedCheck_4323_;
goto v_resetjp_4288_;
}
v_resetjp_4288_:
{
lean_object* v___x_4291_; 
v___x_4291_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_3432_, v_t_3433_, v_results_4284_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_4291_) == 0)
{
lean_object* v_a_4292_; lean_object* v___x_4293_; 
v_a_4292_ = lean_ctor_get(v___x_4291_, 0);
lean_inc(v_a_4292_);
lean_dec_ref_known(v___x_4291_, 1);
v___x_4293_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_3432_, v_t_3433_, v_args_4286_, v_a_3435_);
if (lean_ptr_tag(v___x_4293_) == 0)
{
lean_object* v_a_4294_; lean_object* v___x_4295_; 
v_a_4294_ = lean_ctor_get(v___x_4293_, 0);
lean_inc(v_a_4294_);
lean_dec_ref_known(v___x_4293_, 1);
v___x_4295_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_3432_, v_t_3433_, v_k_4287_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_, v_a_3439_);
if (lean_ptr_tag(v___x_4295_) == 0)
{
lean_object* v_a_4296_; lean_object* v___x_4298_; uint8_t v_isShared_4299_; uint8_t v_isSharedCheck_4306_; 
v_a_4296_ = lean_ctor_get(v___x_4295_, 0);
v_isSharedCheck_4306_ = !lean_is_exclusive(v___x_4295_);
if (v_isSharedCheck_4306_ == 0)
{
v___x_4298_ = v___x_4295_;
v_isShared_4299_ = v_isSharedCheck_4306_;
goto v_resetjp_4297_;
}
else
{
lean_inc(v_a_4296_);
lean_dec(v___x_4295_);
v___x_4298_ = lean_box(0);
v_isShared_4299_ = v_isSharedCheck_4306_;
goto v_resetjp_4297_;
}
v_resetjp_4297_:
{
lean_object* v___x_4301_; 
if (v_isShared_4290_ == 0)
{
lean_ctor_set(v___x_4289_, 3, v_a_4296_);
lean_ctor_set(v___x_4289_, 2, v_a_4294_);
lean_ctor_set(v___x_4289_, 0, v_a_4292_);
v___x_4301_ = v___x_4289_;
goto v_reusejp_4300_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v_a_4292_);
lean_ctor_set(v_reuseFailAlloc_4305_, 1, v_fn_4285_);
lean_ctor_set(v_reuseFailAlloc_4305_, 2, v_a_4294_);
lean_ctor_set(v_reuseFailAlloc_4305_, 3, v_a_4296_);
v___x_4301_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4300_;
}
v_reusejp_4300_:
{
lean_object* v___x_4303_; 
if (v_isShared_4299_ == 0)
{
lean_ctor_set(v___x_4298_, 0, v___x_4301_);
v___x_4303_ = v___x_4298_;
goto v_reusejp_4302_;
}
else
{
lean_object* v_reuseFailAlloc_4304_; 
v_reuseFailAlloc_4304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4304_, 0, v___x_4301_);
v___x_4303_ = v_reuseFailAlloc_4304_;
goto v_reusejp_4302_;
}
v_reusejp_4302_:
{
return v___x_4303_;
}
}
}
}
else
{
lean_dec(v_a_4294_);
lean_dec(v_a_4292_);
lean_del_object(v___x_4289_);
lean_dec(v_fn_4285_);
return v___x_4295_;
}
}
else
{
lean_object* v_a_4307_; lean_object* v___x_4309_; uint8_t v_isShared_4310_; uint8_t v_isSharedCheck_4314_; 
lean_dec(v_a_4292_);
lean_del_object(v___x_4289_);
lean_dec_ref(v_k_4287_);
lean_dec(v_fn_4285_);
v_a_4307_ = lean_ctor_get(v___x_4293_, 0);
v_isSharedCheck_4314_ = !lean_is_exclusive(v___x_4293_);
if (v_isSharedCheck_4314_ == 0)
{
v___x_4309_ = v___x_4293_;
v_isShared_4310_ = v_isSharedCheck_4314_;
goto v_resetjp_4308_;
}
else
{
lean_inc(v_a_4307_);
lean_dec(v___x_4293_);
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
else
{
lean_object* v_a_4315_; lean_object* v___x_4317_; uint8_t v_isShared_4318_; uint8_t v_isSharedCheck_4322_; 
lean_del_object(v___x_4289_);
lean_dec_ref(v_k_4287_);
lean_dec_ref(v_args_4286_);
lean_dec(v_fn_4285_);
v_a_4315_ = lean_ctor_get(v___x_4291_, 0);
v_isSharedCheck_4322_ = !lean_is_exclusive(v___x_4291_);
if (v_isSharedCheck_4322_ == 0)
{
v___x_4317_ = v___x_4291_;
v_isShared_4318_ = v_isSharedCheck_4322_;
goto v_resetjp_4316_;
}
else
{
lean_inc(v_a_4315_);
lean_dec(v___x_4291_);
v___x_4317_ = lean_box(0);
v_isShared_4318_ = v_isSharedCheck_4322_;
goto v_resetjp_4316_;
}
v_resetjp_4316_:
{
lean_object* v___x_4320_; 
if (v_isShared_4318_ == 0)
{
v___x_4320_ = v___x_4317_;
goto v_reusejp_4319_;
}
else
{
lean_object* v_reuseFailAlloc_4321_; 
v_reuseFailAlloc_4321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4321_, 0, v_a_4315_);
v___x_4320_ = v_reuseFailAlloc_4321_;
goto v_reusejp_4319_;
}
v_reusejp_4319_:
{
return v___x_4320_;
}
}
}
}
}
case 15:
{
lean_object* v_args_4324_; lean_object* v___x_4326_; uint8_t v_isShared_4327_; uint8_t v_isSharedCheck_4348_; 
v_args_4324_ = lean_ctor_get(v_code_3434_, 0);
v_isSharedCheck_4348_ = !lean_is_exclusive(v_code_3434_);
if (v_isSharedCheck_4348_ == 0)
{
v___x_4326_ = v_code_3434_;
v_isShared_4327_ = v_isSharedCheck_4348_;
goto v_resetjp_4325_;
}
else
{
lean_inc(v_args_4324_);
lean_dec(v_code_3434_);
v___x_4326_ = lean_box(0);
v_isShared_4327_ = v_isSharedCheck_4348_;
goto v_resetjp_4325_;
}
v_resetjp_4325_:
{
lean_object* v___x_4328_; 
v___x_4328_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_3432_, v_t_3433_, v_args_4324_, v_a_3435_);
if (lean_ptr_tag(v___x_4328_) == 0)
{
lean_object* v_a_4329_; lean_object* v___x_4331_; uint8_t v_isShared_4332_; uint8_t v_isSharedCheck_4339_; 
v_a_4329_ = lean_ctor_get(v___x_4328_, 0);
v_isSharedCheck_4339_ = !lean_is_exclusive(v___x_4328_);
if (v_isSharedCheck_4339_ == 0)
{
v___x_4331_ = v___x_4328_;
v_isShared_4332_ = v_isSharedCheck_4339_;
goto v_resetjp_4330_;
}
else
{
lean_inc(v_a_4329_);
lean_dec(v___x_4328_);
v___x_4331_ = lean_box(0);
v_isShared_4332_ = v_isSharedCheck_4339_;
goto v_resetjp_4330_;
}
v_resetjp_4330_:
{
lean_object* v___x_4334_; 
if (v_isShared_4327_ == 0)
{
lean_ctor_set(v___x_4326_, 0, v_a_4329_);
v___x_4334_ = v___x_4326_;
goto v_reusejp_4333_;
}
else
{
lean_object* v_reuseFailAlloc_4338_; 
v_reuseFailAlloc_4338_ = lean_alloc_ctor(15, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4338_, 0, v_a_4329_);
v___x_4334_ = v_reuseFailAlloc_4338_;
goto v_reusejp_4333_;
}
v_reusejp_4333_:
{
lean_object* v___x_4336_; 
if (v_isShared_4332_ == 0)
{
lean_ctor_set(v___x_4331_, 0, v___x_4334_);
v___x_4336_ = v___x_4331_;
goto v_reusejp_4335_;
}
else
{
lean_object* v_reuseFailAlloc_4337_; 
v_reuseFailAlloc_4337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4337_, 0, v___x_4334_);
v___x_4336_ = v_reuseFailAlloc_4337_;
goto v_reusejp_4335_;
}
v_reusejp_4335_:
{
return v___x_4336_;
}
}
}
}
else
{
lean_object* v_a_4340_; lean_object* v___x_4342_; uint8_t v_isShared_4343_; uint8_t v_isSharedCheck_4347_; 
lean_del_object(v___x_4326_);
v_a_4340_ = lean_ctor_get(v___x_4328_, 0);
v_isSharedCheck_4347_ = !lean_is_exclusive(v___x_4328_);
if (v_isSharedCheck_4347_ == 0)
{
v___x_4342_ = v___x_4328_;
v_isShared_4343_ = v_isSharedCheck_4347_;
goto v_resetjp_4341_;
}
else
{
lean_inc(v_a_4340_);
lean_dec(v___x_4328_);
v___x_4342_ = lean_box(0);
v_isShared_4343_ = v_isSharedCheck_4347_;
goto v_resetjp_4341_;
}
v_resetjp_4341_:
{
lean_object* v___x_4345_; 
if (v_isShared_4343_ == 0)
{
v___x_4345_ = v___x_4342_;
goto v_reusejp_4344_;
}
else
{
lean_object* v_reuseFailAlloc_4346_; 
v_reuseFailAlloc_4346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4346_, 0, v_a_4340_);
v___x_4345_ = v_reuseFailAlloc_4346_;
goto v_reusejp_4344_;
}
v_reusejp_4344_:
{
return v___x_4345_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDeclImp(uint8_t v_pu_4349_, uint8_t v_t_4350_, lean_object* v_decl_4351_, lean_object* v_a_4352_, lean_object* v_a_4353_, lean_object* v_a_4354_, lean_object* v_a_4355_, lean_object* v_a_4356_){
_start:
{
lean_object* v_params_4358_; lean_object* v_type_4359_; lean_object* v_value_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; 
v_params_4358_ = lean_ctor_get(v_decl_4351_, 2);
v_type_4359_ = lean_ctor_get(v_decl_4351_, 3);
v_value_4360_ = lean_ctor_get(v_decl_4351_, 4);
lean_inc_ref(v_type_4359_);
v___x_4361_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_4349_, v_a_4352_, v_t_4350_, v_type_4359_);
lean_inc_ref(v_params_4358_);
v___x_4362_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_4349_, v_t_4350_, v_params_4358_, v_a_4352_, v_a_4353_, v_a_4354_, v_a_4355_, v_a_4356_);
if (lean_ptr_tag(v___x_4362_) == 0)
{
lean_object* v_a_4363_; lean_object* v___x_4364_; 
v_a_4363_ = lean_ctor_get(v___x_4362_, 0);
lean_inc(v_a_4363_);
lean_dec_ref_known(v___x_4362_, 1);
lean_inc_ref(v_value_4360_);
v___x_4364_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_4349_, v_t_4350_, v_value_4360_, v_a_4352_, v_a_4353_, v_a_4354_, v_a_4355_, v_a_4356_);
if (lean_ptr_tag(v___x_4364_) == 0)
{
lean_object* v_a_4365_; lean_object* v___x_4366_; 
v_a_4365_ = lean_ctor_get(v___x_4364_, 0);
lean_inc(v_a_4365_);
lean_dec_ref_known(v___x_4364_, 1);
v___x_4366_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_4349_, v_decl_4351_, v___x_4361_, v_a_4363_, v_a_4365_, v_a_4354_);
return v___x_4366_;
}
else
{
lean_object* v_a_4367_; lean_object* v___x_4369_; uint8_t v_isShared_4370_; uint8_t v_isSharedCheck_4374_; 
lean_dec(v_a_4363_);
lean_dec_ref(v___x_4361_);
lean_dec_ref(v_decl_4351_);
v_a_4367_ = lean_ctor_get(v___x_4364_, 0);
v_isSharedCheck_4374_ = !lean_is_exclusive(v___x_4364_);
if (v_isSharedCheck_4374_ == 0)
{
v___x_4369_ = v___x_4364_;
v_isShared_4370_ = v_isSharedCheck_4374_;
goto v_resetjp_4368_;
}
else
{
lean_inc(v_a_4367_);
lean_dec(v___x_4364_);
v___x_4369_ = lean_box(0);
v_isShared_4370_ = v_isSharedCheck_4374_;
goto v_resetjp_4368_;
}
v_resetjp_4368_:
{
lean_object* v___x_4372_; 
if (v_isShared_4370_ == 0)
{
v___x_4372_ = v___x_4369_;
goto v_reusejp_4371_;
}
else
{
lean_object* v_reuseFailAlloc_4373_; 
v_reuseFailAlloc_4373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4373_, 0, v_a_4367_);
v___x_4372_ = v_reuseFailAlloc_4373_;
goto v_reusejp_4371_;
}
v_reusejp_4371_:
{
return v___x_4372_;
}
}
}
}
else
{
lean_object* v_a_4375_; lean_object* v___x_4377_; uint8_t v_isShared_4378_; uint8_t v_isSharedCheck_4382_; 
lean_dec_ref(v___x_4361_);
lean_dec_ref(v_decl_4351_);
v_a_4375_ = lean_ctor_get(v___x_4362_, 0);
v_isSharedCheck_4382_ = !lean_is_exclusive(v___x_4362_);
if (v_isSharedCheck_4382_ == 0)
{
v___x_4377_ = v___x_4362_;
v_isShared_4378_ = v_isSharedCheck_4382_;
goto v_resetjp_4376_;
}
else
{
lean_inc(v_a_4375_);
lean_dec(v___x_4362_);
v___x_4377_ = lean_box(0);
v_isShared_4378_ = v_isSharedCheck_4382_;
goto v_resetjp_4376_;
}
v_resetjp_4376_:
{
lean_object* v___x_4380_; 
if (v_isShared_4378_ == 0)
{
v___x_4380_ = v___x_4377_;
goto v_reusejp_4379_;
}
else
{
lean_object* v_reuseFailAlloc_4381_; 
v_reuseFailAlloc_4381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4381_, 0, v_a_4375_);
v___x_4380_ = v_reuseFailAlloc_4381_;
goto v_reusejp_4379_;
}
v_reusejp_4379_:
{
return v___x_4380_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDeclImp___boxed(lean_object* v_pu_4383_, lean_object* v_t_4384_, lean_object* v_decl_4385_, lean_object* v_a_4386_, lean_object* v_a_4387_, lean_object* v_a_4388_, lean_object* v_a_4389_, lean_object* v_a_4390_, lean_object* v_a_4391_){
_start:
{
uint8_t v_pu_boxed_4392_; uint8_t v_t_boxed_4393_; lean_object* v_res_4394_; 
v_pu_boxed_4392_ = lean_unbox(v_pu_4383_);
v_t_boxed_4393_ = lean_unbox(v_t_4384_);
v_res_4394_ = l_Lean_Compiler_LCNF_normFunDeclImp(v_pu_boxed_4392_, v_t_boxed_4393_, v_decl_4385_, v_a_4386_, v_a_4387_, v_a_4388_, v_a_4389_, v_a_4390_);
lean_dec(v_a_4390_);
lean_dec_ref(v_a_4389_);
lean_dec(v_a_4388_);
lean_dec_ref(v_a_4387_);
lean_dec_ref(v_a_4386_);
return v_res_4394_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4___boxed(lean_object* v_pu_4395_, lean_object* v_t_4396_, lean_object* v_i_4397_, lean_object* v_as_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_){
_start:
{
uint8_t v_pu_boxed_4405_; uint8_t v_t_boxed_4406_; lean_object* v_res_4407_; 
v_pu_boxed_4405_ = lean_unbox(v_pu_4395_);
v_t_boxed_4406_ = lean_unbox(v_t_4396_);
v_res_4407_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normCodeImp_spec__4(v_pu_boxed_4405_, v_t_boxed_4406_, v_i_4397_, v_as_4398_, v___y_4399_, v___y_4400_, v___y_4401_, v___y_4402_, v___y_4403_);
lean_dec(v___y_4403_);
lean_dec_ref(v___y_4402_);
lean_dec(v___y_4401_);
lean_dec_ref(v___y_4400_);
lean_dec_ref(v___y_4399_);
return v_res_4407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCodeImp___boxed(lean_object* v_pu_4408_, lean_object* v_t_4409_, lean_object* v_code_4410_, lean_object* v_a_4411_, lean_object* v_a_4412_, lean_object* v_a_4413_, lean_object* v_a_4414_, lean_object* v_a_4415_, lean_object* v_a_4416_){
_start:
{
uint8_t v_pu_boxed_4417_; uint8_t v_t_boxed_4418_; lean_object* v_res_4419_; 
v_pu_boxed_4417_ = lean_unbox(v_pu_4408_);
v_t_boxed_4418_ = lean_unbox(v_t_4409_);
v_res_4419_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_boxed_4417_, v_t_boxed_4418_, v_code_4410_, v_a_4411_, v_a_4412_, v_a_4413_, v_a_4414_, v_a_4415_);
lean_dec(v_a_4415_);
lean_dec_ref(v_a_4414_);
lean_dec(v_a_4413_);
lean_dec_ref(v_a_4412_);
lean_dec_ref(v_a_4411_);
return v_res_4419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2(uint8_t v_pu_4420_, uint8_t v_t_4421_, uint8_t v_pu_4422_, uint8_t v_t_4423_, lean_object* v_decl_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_, lean_object* v___y_4429_){
_start:
{
lean_object* v___x_4431_; 
v___x_4431_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___redArg(v_pu_4422_, v_t_4423_, v_decl_4424_, v___y_4425_, v___y_4427_);
return v___x_4431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2___boxed(lean_object* v_pu_4432_, lean_object* v_t_4433_, lean_object* v_pu_4434_, lean_object* v_t_4435_, lean_object* v_decl_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_){
_start:
{
uint8_t v_pu_boxed_4443_; uint8_t v_t_boxed_4444_; uint8_t v_pu_boxed_4445_; uint8_t v_t_boxed_4446_; lean_object* v_res_4447_; 
v_pu_boxed_4443_ = lean_unbox(v_pu_4432_);
v_t_boxed_4444_ = lean_unbox(v_t_4433_);
v_pu_boxed_4445_ = lean_unbox(v_pu_4434_);
v_t_boxed_4446_ = lean_unbox(v_t_4435_);
v_res_4447_ = l_Lean_Compiler_LCNF_normLetDecl___at___00Lean_Compiler_LCNF_normCodeImp_spec__2(v_pu_boxed_4443_, v_t_boxed_4444_, v_pu_boxed_4445_, v_t_boxed_4446_, v_decl_4436_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_, v___y_4441_);
lean_dec(v___y_4441_);
lean_dec_ref(v___y_4440_);
lean_dec(v___y_4439_);
lean_dec_ref(v___y_4438_);
lean_dec_ref(v___y_4437_);
return v_res_4447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3(uint8_t v_pu_4448_, uint8_t v_t_4449_, uint8_t v_pu_4450_, uint8_t v_t_4451_, lean_object* v_args_4452_, lean_object* v___y_4453_, lean_object* v___y_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_){
_start:
{
lean_object* v___x_4459_; 
v___x_4459_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___redArg(v_pu_4450_, v_t_4451_, v_args_4452_, v___y_4453_);
return v___x_4459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3___boxed(lean_object* v_pu_4460_, lean_object* v_t_4461_, lean_object* v_pu_4462_, lean_object* v_t_4463_, lean_object* v_args_4464_, lean_object* v___y_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_, lean_object* v___y_4470_){
_start:
{
uint8_t v_pu_boxed_4471_; uint8_t v_t_boxed_4472_; uint8_t v_pu_boxed_4473_; uint8_t v_t_boxed_4474_; lean_object* v_res_4475_; 
v_pu_boxed_4471_ = lean_unbox(v_pu_4460_);
v_t_boxed_4472_ = lean_unbox(v_t_4461_);
v_pu_boxed_4473_ = lean_unbox(v_pu_4462_);
v_t_boxed_4474_ = lean_unbox(v_t_4463_);
v_res_4475_ = l_Lean_Compiler_LCNF_normArgs___at___00Lean_Compiler_LCNF_normCodeImp_spec__3(v_pu_boxed_4471_, v_t_boxed_4472_, v_pu_boxed_4473_, v_t_boxed_4474_, v_args_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_);
lean_dec(v___y_4469_);
lean_dec_ref(v___y_4468_);
lean_dec(v___y_4467_);
lean_dec_ref(v___y_4466_);
lean_dec_ref(v___y_4465_);
return v_res_4475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0(uint8_t v_pu_4476_, uint8_t v_t_4477_, uint8_t v_pu_4478_, uint8_t v_t_4479_, lean_object* v_ps_4480_, lean_object* v___y_4481_, lean_object* v___y_4482_, lean_object* v___y_4483_, lean_object* v___y_4484_, lean_object* v___y_4485_){
_start:
{
lean_object* v___x_4487_; 
v___x_4487_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___redArg(v_pu_4478_, v_t_4479_, v_ps_4480_, v___y_4481_, v___y_4482_, v___y_4483_, v___y_4484_, v___y_4485_);
return v___x_4487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0___boxed(lean_object* v_pu_4488_, lean_object* v_t_4489_, lean_object* v_pu_4490_, lean_object* v_t_4491_, lean_object* v_ps_4492_, lean_object* v___y_4493_, lean_object* v___y_4494_, lean_object* v___y_4495_, lean_object* v___y_4496_, lean_object* v___y_4497_, lean_object* v___y_4498_){
_start:
{
uint8_t v_pu_boxed_4499_; uint8_t v_t_boxed_4500_; uint8_t v_pu_boxed_4501_; uint8_t v_t_boxed_4502_; lean_object* v_res_4503_; 
v_pu_boxed_4499_ = lean_unbox(v_pu_4488_);
v_t_boxed_4500_ = lean_unbox(v_t_4489_);
v_pu_boxed_4501_ = lean_unbox(v_pu_4490_);
v_t_boxed_4502_ = lean_unbox(v_t_4491_);
v_res_4503_ = l_Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0(v_pu_boxed_4499_, v_t_boxed_4500_, v_pu_boxed_4501_, v_t_boxed_4502_, v_ps_4492_, v___y_4493_, v___y_4494_, v___y_4495_, v___y_4496_, v___y_4497_);
lean_dec(v___y_4497_);
lean_dec_ref(v___y_4496_);
lean_dec(v___y_4495_);
lean_dec_ref(v___y_4494_);
lean_dec_ref(v___y_4493_);
return v_res_4503_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0(uint8_t v_pu_4504_, uint8_t v_t_4505_, lean_object* v_i_4506_, lean_object* v_as_4507_, lean_object* v___y_4508_, lean_object* v___y_4509_, lean_object* v___y_4510_, lean_object* v___y_4511_, lean_object* v___y_4512_){
_start:
{
lean_object* v___x_4514_; 
v___x_4514_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___redArg(v_pu_4504_, v_t_4505_, v_i_4506_, v_as_4507_, v___y_4508_, v___y_4510_);
return v___x_4514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0___boxed(lean_object* v_pu_4515_, lean_object* v_t_4516_, lean_object* v_i_4517_, lean_object* v_as_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_){
_start:
{
uint8_t v_pu_boxed_4525_; uint8_t v_t_boxed_4526_; lean_object* v_res_4527_; 
v_pu_boxed_4525_ = lean_unbox(v_pu_4515_);
v_t_boxed_4526_ = lean_unbox(v_t_4516_);
v_res_4527_ = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_normParams___at___00Lean_Compiler_LCNF_normFunDeclImp_spec__0_spec__0(v_pu_boxed_4525_, v_t_boxed_4526_, v_i_4517_, v_as_4518_, v___y_4519_, v___y_4520_, v___y_4521_, v___y_4522_, v___y_4523_);
lean_dec(v___y_4523_);
lean_dec_ref(v___y_4522_);
lean_dec(v___y_4521_);
lean_dec_ref(v___y_4520_);
lean_dec_ref(v___y_4519_);
return v_res_4527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0(uint8_t v_pu_4528_, uint8_t v_t_4529_, lean_object* v_decl_4530_, lean_object* v_inst_4531_, lean_object* v_____do__lift_4532_){
_start:
{
lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; 
v___x_4533_ = lean_box(v_pu_4528_);
v___x_4534_ = lean_box(v_t_4529_);
v___x_4535_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFunDeclImp___boxed), 9, 4);
lean_closure_set(v___x_4535_, 0, v___x_4533_);
lean_closure_set(v___x_4535_, 1, v___x_4534_);
lean_closure_set(v___x_4535_, 2, v_decl_4530_);
lean_closure_set(v___x_4535_, 3, v_____do__lift_4532_);
v___x_4536_ = lean_apply_2(v_inst_4531_, lean_box(0), v___x_4535_);
return v___x_4536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed(lean_object* v_pu_4537_, lean_object* v_t_4538_, lean_object* v_decl_4539_, lean_object* v_inst_4540_, lean_object* v_____do__lift_4541_){
_start:
{
uint8_t v_pu_boxed_4542_; uint8_t v_t_boxed_4543_; lean_object* v_res_4544_; 
v_pu_boxed_4542_ = lean_unbox(v_pu_4537_);
v_t_boxed_4543_ = lean_unbox(v_t_4538_);
v_res_4544_ = l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0(v_pu_boxed_4542_, v_t_boxed_4543_, v_decl_4539_, v_inst_4540_, v_____do__lift_4541_);
return v_res_4544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg(uint8_t v_pu_4545_, uint8_t v_t_4546_, lean_object* v_inst_4547_, lean_object* v_inst_4548_, lean_object* v_inst_4549_, lean_object* v_decl_4550_){
_start:
{
lean_object* v_toBind_4551_; lean_object* v___x_4552_; lean_object* v___x_4553_; lean_object* v___f_4554_; lean_object* v___x_4555_; 
v_toBind_4551_ = lean_ctor_get(v_inst_4548_, 1);
lean_inc(v_toBind_4551_);
lean_dec_ref(v_inst_4548_);
v___x_4552_ = lean_box(v_pu_4545_);
v___x_4553_ = lean_box(v_t_4546_);
v___f_4554_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4554_, 0, v___x_4552_);
lean_closure_set(v___f_4554_, 1, v___x_4553_);
lean_closure_set(v___f_4554_, 2, v_decl_4550_);
lean_closure_set(v___f_4554_, 3, v_inst_4547_);
v___x_4555_ = lean_apply_4(v_toBind_4551_, lean_box(0), lean_box(0), v_inst_4549_, v___f_4554_);
return v___x_4555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___redArg___boxed(lean_object* v_pu_4556_, lean_object* v_t_4557_, lean_object* v_inst_4558_, lean_object* v_inst_4559_, lean_object* v_inst_4560_, lean_object* v_decl_4561_){
_start:
{
uint8_t v_pu_boxed_4562_; uint8_t v_t_boxed_4563_; lean_object* v_res_4564_; 
v_pu_boxed_4562_ = lean_unbox(v_pu_4556_);
v_t_boxed_4563_ = lean_unbox(v_t_4557_);
v_res_4564_ = l_Lean_Compiler_LCNF_normFunDecl___redArg(v_pu_boxed_4562_, v_t_boxed_4563_, v_inst_4558_, v_inst_4559_, v_inst_4560_, v_decl_4561_);
return v_res_4564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl(lean_object* v_m_4565_, uint8_t v_pu_4566_, uint8_t v_t_4567_, lean_object* v_inst_4568_, lean_object* v_inst_4569_, lean_object* v_inst_4570_, lean_object* v_decl_4571_){
_start:
{
lean_object* v_toBind_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___f_4575_; lean_object* v___x_4576_; 
v_toBind_4572_ = lean_ctor_get(v_inst_4569_, 1);
lean_inc(v_toBind_4572_);
lean_dec_ref(v_inst_4569_);
v___x_4573_ = lean_box(v_pu_4566_);
v___x_4574_ = lean_box(v_t_4567_);
v___f_4575_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normFunDecl___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4575_, 0, v___x_4573_);
lean_closure_set(v___f_4575_, 1, v___x_4574_);
lean_closure_set(v___f_4575_, 2, v_decl_4571_);
lean_closure_set(v___f_4575_, 3, v_inst_4568_);
v___x_4576_ = lean_apply_4(v_toBind_4572_, lean_box(0), lean_box(0), v_inst_4570_, v___f_4575_);
return v___x_4576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normFunDecl___boxed(lean_object* v_m_4577_, lean_object* v_pu_4578_, lean_object* v_t_4579_, lean_object* v_inst_4580_, lean_object* v_inst_4581_, lean_object* v_inst_4582_, lean_object* v_decl_4583_){
_start:
{
uint8_t v_pu_boxed_4584_; uint8_t v_t_boxed_4585_; lean_object* v_res_4586_; 
v_pu_boxed_4584_ = lean_unbox(v_pu_4578_);
v_t_boxed_4585_ = lean_unbox(v_t_4579_);
v_res_4586_ = l_Lean_Compiler_LCNF_normFunDecl(v_m_4577_, v_pu_boxed_4584_, v_t_boxed_4585_, v_inst_4580_, v_inst_4581_, v_inst_4582_, v_decl_4583_);
return v_res_4586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___lam__0(uint8_t v_pu_4587_, uint8_t v_t_4588_, lean_object* v_code_4589_, lean_object* v_inst_4590_, lean_object* v_____do__lift_4591_){
_start:
{
lean_object* v___x_4592_; lean_object* v___x_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; 
v___x_4592_ = lean_box(v_pu_4587_);
v___x_4593_ = lean_box(v_t_4588_);
v___x_4594_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normCodeImp___boxed), 9, 4);
lean_closure_set(v___x_4594_, 0, v___x_4592_);
lean_closure_set(v___x_4594_, 1, v___x_4593_);
lean_closure_set(v___x_4594_, 2, v_code_4589_);
lean_closure_set(v___x_4594_, 3, v_____do__lift_4591_);
v___x_4595_ = lean_apply_2(v_inst_4590_, lean_box(0), v___x_4594_);
return v___x_4595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed(lean_object* v_pu_4596_, lean_object* v_t_4597_, lean_object* v_code_4598_, lean_object* v_inst_4599_, lean_object* v_____do__lift_4600_){
_start:
{
uint8_t v_pu_boxed_4601_; uint8_t v_t_boxed_4602_; lean_object* v_res_4603_; 
v_pu_boxed_4601_ = lean_unbox(v_pu_4596_);
v_t_boxed_4602_ = lean_unbox(v_t_4597_);
v_res_4603_ = l_Lean_Compiler_LCNF_normCode___redArg___lam__0(v_pu_boxed_4601_, v_t_boxed_4602_, v_code_4598_, v_inst_4599_, v_____do__lift_4600_);
return v_res_4603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg(uint8_t v_pu_4604_, uint8_t v_t_4605_, lean_object* v_inst_4606_, lean_object* v_inst_4607_, lean_object* v_inst_4608_, lean_object* v_code_4609_){
_start:
{
lean_object* v_toBind_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___f_4613_; lean_object* v___x_4614_; 
v_toBind_4610_ = lean_ctor_get(v_inst_4607_, 1);
lean_inc(v_toBind_4610_);
lean_dec_ref(v_inst_4607_);
v___x_4611_ = lean_box(v_pu_4604_);
v___x_4612_ = lean_box(v_t_4605_);
v___f_4613_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4613_, 0, v___x_4611_);
lean_closure_set(v___f_4613_, 1, v___x_4612_);
lean_closure_set(v___f_4613_, 2, v_code_4609_);
lean_closure_set(v___f_4613_, 3, v_inst_4606_);
v___x_4614_ = lean_apply_4(v_toBind_4610_, lean_box(0), lean_box(0), v_inst_4608_, v___f_4613_);
return v___x_4614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___redArg___boxed(lean_object* v_pu_4615_, lean_object* v_t_4616_, lean_object* v_inst_4617_, lean_object* v_inst_4618_, lean_object* v_inst_4619_, lean_object* v_code_4620_){
_start:
{
uint8_t v_pu_boxed_4621_; uint8_t v_t_boxed_4622_; lean_object* v_res_4623_; 
v_pu_boxed_4621_ = lean_unbox(v_pu_4615_);
v_t_boxed_4622_ = lean_unbox(v_t_4616_);
v_res_4623_ = l_Lean_Compiler_LCNF_normCode___redArg(v_pu_boxed_4621_, v_t_boxed_4622_, v_inst_4617_, v_inst_4618_, v_inst_4619_, v_code_4620_);
return v_res_4623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode(lean_object* v_m_4624_, uint8_t v_pu_4625_, uint8_t v_t_4626_, lean_object* v_inst_4627_, lean_object* v_inst_4628_, lean_object* v_inst_4629_, lean_object* v_code_4630_){
_start:
{
lean_object* v_toBind_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___f_4634_; lean_object* v___x_4635_; 
v_toBind_4631_ = lean_ctor_get(v_inst_4628_, 1);
lean_inc(v_toBind_4631_);
lean_dec_ref(v_inst_4628_);
v___x_4632_ = lean_box(v_pu_4625_);
v___x_4633_ = lean_box(v_t_4626_);
v___f_4634_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_normCode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_4634_, 0, v___x_4632_);
lean_closure_set(v___f_4634_, 1, v___x_4633_);
lean_closure_set(v___f_4634_, 2, v_code_4630_);
lean_closure_set(v___f_4634_, 3, v_inst_4627_);
v___x_4635_ = lean_apply_4(v_toBind_4631_, lean_box(0), lean_box(0), v_inst_4629_, v___f_4634_);
return v___x_4635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_normCode___boxed(lean_object* v_m_4636_, lean_object* v_pu_4637_, lean_object* v_t_4638_, lean_object* v_inst_4639_, lean_object* v_inst_4640_, lean_object* v_inst_4641_, lean_object* v_code_4642_){
_start:
{
uint8_t v_pu_boxed_4643_; uint8_t v_t_boxed_4644_; lean_object* v_res_4645_; 
v_pu_boxed_4643_ = lean_unbox(v_pu_4637_);
v_t_boxed_4644_ = lean_unbox(v_t_4638_);
v_res_4645_ = l_Lean_Compiler_LCNF_normCode(v_m_4636_, v_pu_boxed_4643_, v_t_boxed_4644_, v_inst_4639_, v_inst_4640_, v_inst_4641_, v_code_4642_);
return v_res_4645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___redArg(uint8_t v_pu_4646_, lean_object* v_e_4647_, lean_object* v_s_4648_, uint8_t v_translator_4649_){
_start:
{
lean_object* v___x_4651_; lean_object* v___x_4652_; 
v___x_4651_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_normExprImp_go(v_pu_4646_, v_s_4648_, v_translator_4649_, v_e_4647_);
v___x_4652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4652_, 0, v___x_4651_);
return v___x_4652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___redArg___boxed(lean_object* v_pu_4653_, lean_object* v_e_4654_, lean_object* v_s_4655_, lean_object* v_translator_4656_, lean_object* v_a_4657_){
_start:
{
uint8_t v_pu_boxed_4658_; uint8_t v_translator_boxed_4659_; lean_object* v_res_4660_; 
v_pu_boxed_4658_ = lean_unbox(v_pu_4653_);
v_translator_boxed_4659_ = lean_unbox(v_translator_4656_);
v_res_4660_ = l_Lean_Compiler_LCNF_replaceExprFVars___redArg(v_pu_boxed_4658_, v_e_4654_, v_s_4655_, v_translator_boxed_4659_);
lean_dec_ref(v_s_4655_);
return v_res_4660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars(uint8_t v_pu_4661_, lean_object* v_e_4662_, lean_object* v_s_4663_, uint8_t v_translator_4664_, lean_object* v_a_4665_, lean_object* v_a_4666_, lean_object* v_a_4667_, lean_object* v_a_4668_){
_start:
{
lean_object* v___x_4670_; 
v___x_4670_ = l_Lean_Compiler_LCNF_replaceExprFVars___redArg(v_pu_4661_, v_e_4662_, v_s_4663_, v_translator_4664_);
return v___x_4670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceExprFVars___boxed(lean_object* v_pu_4671_, lean_object* v_e_4672_, lean_object* v_s_4673_, lean_object* v_translator_4674_, lean_object* v_a_4675_, lean_object* v_a_4676_, lean_object* v_a_4677_, lean_object* v_a_4678_, lean_object* v_a_4679_){
_start:
{
uint8_t v_pu_boxed_4680_; uint8_t v_translator_boxed_4681_; lean_object* v_res_4682_; 
v_pu_boxed_4680_ = lean_unbox(v_pu_4671_);
v_translator_boxed_4681_ = lean_unbox(v_translator_4674_);
v_res_4682_ = l_Lean_Compiler_LCNF_replaceExprFVars(v_pu_boxed_4680_, v_e_4672_, v_s_4673_, v_translator_boxed_4681_, v_a_4675_, v_a_4676_, v_a_4677_, v_a_4678_);
lean_dec(v_a_4678_);
lean_dec_ref(v_a_4677_);
lean_dec(v_a_4676_);
lean_dec_ref(v_a_4675_);
lean_dec_ref(v_s_4673_);
return v_res_4682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceFVars(uint8_t v_pu_4683_, lean_object* v_code_4684_, lean_object* v_s_4685_, uint8_t v_translator_4686_, lean_object* v_a_4687_, lean_object* v_a_4688_, lean_object* v_a_4689_, lean_object* v_a_4690_){
_start:
{
lean_object* v___x_4692_; 
v___x_4692_ = l_Lean_Compiler_LCNF_normCodeImp(v_pu_4683_, v_translator_4686_, v_code_4684_, v_s_4685_, v_a_4687_, v_a_4688_, v_a_4689_, v_a_4690_);
return v___x_4692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_replaceFVars___boxed(lean_object* v_pu_4693_, lean_object* v_code_4694_, lean_object* v_s_4695_, lean_object* v_translator_4696_, lean_object* v_a_4697_, lean_object* v_a_4698_, lean_object* v_a_4699_, lean_object* v_a_4700_, lean_object* v_a_4701_){
_start:
{
uint8_t v_pu_boxed_4702_; uint8_t v_translator_boxed_4703_; lean_object* v_res_4704_; 
v_pu_boxed_4702_ = lean_unbox(v_pu_4693_);
v_translator_boxed_4703_ = lean_unbox(v_translator_4696_);
v_res_4704_ = l_Lean_Compiler_LCNF_replaceFVars(v_pu_boxed_4702_, v_code_4694_, v_s_4695_, v_translator_boxed_4703_, v_a_4697_, v_a_4698_, v_a_4699_, v_a_4700_);
lean_dec(v_a_4700_);
lean_dec_ref(v_a_4699_);
lean_dec(v_a_4698_);
lean_dec_ref(v_a_4697_);
lean_dec_ref(v_s_4695_);
return v_res_4704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg(lean_object* v_a_4708_){
_start:
{
lean_object* v___x_4710_; lean_object* v___x_4711_; 
v___x_4710_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkFreshJpName___redArg___closed__1));
v___x_4711_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_4710_, v_a_4708_);
return v___x_4711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___redArg___boxed(lean_object* v_a_4712_, lean_object* v_a_4713_){
_start:
{
lean_object* v_res_4714_; 
v_res_4714_ = l_Lean_Compiler_LCNF_mkFreshJpName___redArg(v_a_4712_);
lean_dec(v_a_4712_);
return v_res_4714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName(lean_object* v_a_4715_, lean_object* v_a_4716_, lean_object* v_a_4717_, lean_object* v_a_4718_){
_start:
{
lean_object* v___x_4720_; 
v___x_4720_ = l_Lean_Compiler_LCNF_mkFreshJpName___redArg(v_a_4716_);
return v___x_4720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFreshJpName___boxed(lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_a_4724_, lean_object* v_a_4725_){
_start:
{
lean_object* v_res_4726_; 
v_res_4726_ = l_Lean_Compiler_LCNF_mkFreshJpName(v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_);
lean_dec(v_a_4724_);
lean_dec_ref(v_a_4723_);
lean_dec(v_a_4722_);
lean_dec_ref(v_a_4721_);
return v_res_4726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxParam(uint8_t v_pu_4727_, lean_object* v_type_4728_, uint8_t v_borrow_4729_, lean_object* v_a_4730_, lean_object* v_a_4731_, lean_object* v_a_4732_, lean_object* v_a_4733_){
_start:
{
lean_object* v___x_4735_; lean_object* v___x_4736_; lean_object* v_a_4737_; lean_object* v___x_4738_; 
v___x_4735_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkParam___closed__1));
v___x_4736_ = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_4735_, v_a_4731_);
v_a_4737_ = lean_ctor_get(v___x_4736_, 0);
lean_inc(v_a_4737_);
lean_dec_ref(v___x_4736_);
v___x_4738_ = l_Lean_Compiler_LCNF_mkParam(v_pu_4727_, v_a_4737_, v_type_4728_, v_borrow_4729_, v_a_4730_, v_a_4731_, v_a_4732_, v_a_4733_);
return v___x_4738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxParam___boxed(lean_object* v_pu_4739_, lean_object* v_type_4740_, lean_object* v_borrow_4741_, lean_object* v_a_4742_, lean_object* v_a_4743_, lean_object* v_a_4744_, lean_object* v_a_4745_, lean_object* v_a_4746_){
_start:
{
uint8_t v_pu_boxed_4747_; uint8_t v_borrow_boxed_4748_; lean_object* v_res_4749_; 
v_pu_boxed_4747_ = lean_unbox(v_pu_4739_);
v_borrow_boxed_4748_ = lean_unbox(v_borrow_4741_);
v_res_4749_ = l_Lean_Compiler_LCNF_mkAuxParam(v_pu_boxed_4747_, v_type_4740_, v_borrow_boxed_4748_, v_a_4742_, v_a_4743_, v_a_4744_, v_a_4745_);
lean_dec(v_a_4745_);
lean_dec_ref(v_a_4744_);
lean_dec(v_a_4743_);
lean_dec_ref(v_a_4742_);
return v_res_4749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___redArg(lean_object* v_a_4750_){
_start:
{
lean_object* v_config_4752_; lean_object* v___x_4753_; 
v_config_4752_ = lean_ctor_get(v_a_4750_, 0);
lean_inc_ref(v_config_4752_);
v___x_4753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4753_, 0, v_config_4752_);
return v___x_4753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___redArg___boxed(lean_object* v_a_4754_, lean_object* v_a_4755_){
_start:
{
lean_object* v_res_4756_; 
v_res_4756_ = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_4754_);
lean_dec_ref(v_a_4754_);
return v_res_4756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig(lean_object* v_a_4757_, lean_object* v_a_4758_, lean_object* v_a_4759_, lean_object* v_a_4760_){
_start:
{
lean_object* v___x_4762_; 
v___x_4762_ = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_4757_);
return v___x_4762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getConfig___boxed(lean_object* v_a_4763_, lean_object* v_a_4764_, lean_object* v_a_4765_, lean_object* v_a_4766_, lean_object* v_a_4767_){
_start:
{
lean_object* v_res_4768_; 
v_res_4768_ = l_Lean_Compiler_LCNF_getConfig(v_a_4763_, v_a_4764_, v_a_4765_, v_a_4766_);
lean_dec(v_a_4766_);
lean_dec_ref(v_a_4765_);
lean_dec(v_a_4764_);
lean_dec_ref(v_a_4763_);
return v_res_4768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___redArg(lean_object* v_x_4769_, lean_object* v_s_4770_, uint8_t v_phase_4771_, lean_object* v_a_4772_, lean_object* v_a_4773_){
_start:
{
lean_object* v___x_4775_; lean_object* v___x_4776_; lean_object* v___x_4777_; lean_object* v___x_4778_; lean_object* v___x_4779_; 
v___x_4775_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4772_);
v___x_4776_ = l_Lean_Compiler_LCNF_toConfigOptions(v___x_4775_);
lean_dec_ref(v___x_4775_);
v___x_4777_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4777_, 0, v___x_4776_);
lean_ctor_set_uint8(v___x_4777_, sizeof(void*)*1, v_phase_4771_);
v___x_4778_ = lean_st_mk_ref(v_s_4770_);
lean_inc(v_a_4773_);
lean_inc_ref(v_a_4772_);
lean_inc(v___x_4778_);
v___x_4779_ = lean_apply_5(v_x_4769_, v___x_4777_, v___x_4778_, v_a_4772_, v_a_4773_, lean_box(0));
if (lean_ptr_tag(v___x_4779_) == 0)
{
lean_object* v_a_4780_; lean_object* v___x_4782_; uint8_t v_isShared_4783_; uint8_t v_isSharedCheck_4788_; 
v_a_4780_ = lean_ctor_get(v___x_4779_, 0);
v_isSharedCheck_4788_ = !lean_is_exclusive(v___x_4779_);
if (v_isSharedCheck_4788_ == 0)
{
v___x_4782_ = v___x_4779_;
v_isShared_4783_ = v_isSharedCheck_4788_;
goto v_resetjp_4781_;
}
else
{
lean_inc(v_a_4780_);
lean_dec(v___x_4779_);
v___x_4782_ = lean_box(0);
v_isShared_4783_ = v_isSharedCheck_4788_;
goto v_resetjp_4781_;
}
v_resetjp_4781_:
{
lean_object* v___x_4784_; lean_object* v___x_4786_; 
v___x_4784_ = lean_st_ref_get(v___x_4778_);
lean_dec(v___x_4778_);
lean_dec(v___x_4784_);
if (v_isShared_4783_ == 0)
{
v___x_4786_ = v___x_4782_;
goto v_reusejp_4785_;
}
else
{
lean_object* v_reuseFailAlloc_4787_; 
v_reuseFailAlloc_4787_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4787_, 0, v_a_4780_);
v___x_4786_ = v_reuseFailAlloc_4787_;
goto v_reusejp_4785_;
}
v_reusejp_4785_:
{
return v___x_4786_;
}
}
}
else
{
lean_dec(v___x_4778_);
return v___x_4779_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___redArg___boxed(lean_object* v_x_4789_, lean_object* v_s_4790_, lean_object* v_phase_4791_, lean_object* v_a_4792_, lean_object* v_a_4793_, lean_object* v_a_4794_){
_start:
{
uint8_t v_phase_boxed_4795_; lean_object* v_res_4796_; 
v_phase_boxed_4795_ = lean_unbox(v_phase_4791_);
v_res_4796_ = l_Lean_Compiler_LCNF_CompilerM_run___redArg(v_x_4789_, v_s_4790_, v_phase_boxed_4795_, v_a_4792_, v_a_4793_);
lean_dec(v_a_4793_);
lean_dec_ref(v_a_4792_);
return v_res_4796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run(lean_object* v_00_u03b1_4797_, lean_object* v_x_4798_, lean_object* v_s_4799_, uint8_t v_phase_4800_, lean_object* v_a_4801_, lean_object* v_a_4802_){
_start:
{
lean_object* v___x_4804_; 
v___x_4804_ = l_Lean_Compiler_LCNF_CompilerM_run___redArg(v_x_4798_, v_s_4799_, v_phase_4800_, v_a_4801_, v_a_4802_);
return v___x_4804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_run___boxed(lean_object* v_00_u03b1_4805_, lean_object* v_x_4806_, lean_object* v_s_4807_, lean_object* v_phase_4808_, lean_object* v_a_4809_, lean_object* v_a_4810_, lean_object* v_a_4811_){
_start:
{
uint8_t v_phase_boxed_4812_; lean_object* v_res_4813_; 
v_phase_boxed_4812_ = lean_unbox(v_phase_4808_);
v_res_4813_ = l_Lean_Compiler_LCNF_CompilerM_run(v_00_u03b1_4805_, v_x_4806_, v_s_4807_, v_phase_boxed_4812_, v_a_4809_, v_a_4810_);
lean_dec(v_a_4810_);
lean_dec_ref(v_a_4809_);
return v_res_4813_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_4814_; 
v___x_4814_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_4814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg(){
_start:
{
lean_object* v___x_4816_; 
v___x_4816_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___boxed(lean_object* v___dummy_4817_){
_start:
{
lean_object* v_res_4818_; 
v_res_4818_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg();
return v_res_4818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default(lean_object* v_00_u03b1_4819_, lean_object* v_00_u03b2_4820_, lean_object* v_inst_4821_, lean_object* v_inst_4822_){
_start:
{
lean_object* v___x_4823_; 
v___x_4823_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___boxed(lean_object* v_00_u03b1_4824_, lean_object* v_00_u03b2_4825_, lean_object* v_inst_4826_, lean_object* v_inst_4827_){
_start:
{
lean_object* v_res_4828_; 
v_res_4828_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default(v_00_u03b1_4824_, v_00_u03b2_4825_, v_inst_4826_, v_inst_4827_);
lean_dec_ref(v_inst_4827_);
lean_dec_ref(v_inst_4826_);
return v_res_4828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg(){
_start:
{
lean_object* v___x_4830_; 
v___x_4830_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg___boxed(lean_object* v___dummy_4831_){
_start:
{
lean_object* v_res_4832_; 
v_res_4832_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension___redArg();
return v_res_4832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension(lean_object* v_a_4833_, lean_object* v_a_4834_, lean_object* v_a_4835_, lean_object* v_a_4836_){
_start:
{
lean_object* v___x_4837_; 
v___x_4837_ = lean_obj_once(&l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0, &l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_instInhabitedCacheExtension_default___redArg___closed__0);
return v___x_4837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instInhabitedCacheExtension___boxed(lean_object* v_a_4838_, lean_object* v_a_4839_, lean_object* v_a_4840_, lean_object* v_a_4841_){
_start:
{
lean_object* v_res_4842_; 
v_res_4842_ = l_Lean_Compiler_LCNF_instInhabitedCacheExtension(v_a_4838_, v_a_4839_, v_a_4840_, v_a_4841_);
lean_dec_ref(v_a_4841_);
lean_dec_ref(v_a_4840_);
return v_res_4842_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; 
v___x_4846_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__2));
v___x_4847_ = lean_unsigned_to_nat(14u);
v___x_4848_ = lean_unsigned_to_nat(186u);
v___x_4849_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__1));
v___x_4850_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__0));
v___x_4851_ = l_mkPanicMessageWithDecl(v___x_4850_, v___x_4849_, v___x_4848_, v___x_4847_, v___x_4846_);
return v___x_4851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0(lean_object* v_inst_4852_, lean_object* v_inst_4853_, lean_object* v_snd_4854_, lean_object* v_inst_4855_, lean_object* v_s_4856_, lean_object* v_e_4857_){
_start:
{
lean_object* v_fst_4858_; lean_object* v_snd_4859_; lean_object* v___x_4861_; uint8_t v_isShared_4862_; uint8_t v_isSharedCheck_4874_; 
v_fst_4858_ = lean_ctor_get(v_s_4856_, 0);
v_snd_4859_ = lean_ctor_get(v_s_4856_, 1);
v_isSharedCheck_4874_ = !lean_is_exclusive(v_s_4856_);
if (v_isSharedCheck_4874_ == 0)
{
v___x_4861_ = v_s_4856_;
v_isShared_4862_ = v_isSharedCheck_4874_;
goto v_resetjp_4860_;
}
else
{
lean_inc(v_snd_4859_);
lean_inc(v_fst_4858_);
lean_dec(v_s_4856_);
v___x_4861_ = lean_box(0);
v_isShared_4862_ = v_isSharedCheck_4874_;
goto v_resetjp_4860_;
}
v_resetjp_4860_:
{
lean_object* v___x_4863_; lean_object* v___y_4865_; lean_object* v___x_4870_; 
lean_inc_n(v_e_4857_, 2);
v___x_4863_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4863_, 0, v_e_4857_);
lean_ctor_set(v___x_4863_, 1, v_fst_4858_);
lean_inc_ref(v_inst_4853_);
lean_inc_ref(v_inst_4852_);
v___x_4870_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_4852_, v_inst_4853_, v_snd_4854_, v_e_4857_);
if (!lean_is_scalar(v___x_4870_))
{
lean_object* v_val_4873_; 
v_val_4873_ = lean_ctor_get(v___x_4870_, 0);
lean_inc(v_val_4873_);
lean_dec_ref_known(v___x_4870_, 1);
v___y_4865_ = v_val_4873_;
goto v___jp_4864_;
}
else
{
lean_object* v___x_4871_; lean_object* v___x_4872_; 
v___x_4871_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___closed__3);
v___x_4872_ = l_panic___redArg(v_inst_4855_, v___x_4871_);
v___y_4865_ = v___x_4872_;
goto v___jp_4864_;
}
v___jp_4864_:
{
lean_object* v___x_4866_; lean_object* v___x_4868_; 
v___x_4866_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_4852_, v_inst_4853_, v_snd_4859_, v_e_4857_, v___y_4865_);
if (v_isShared_4862_ == 0)
{
lean_ctor_set(v___x_4861_, 1, v___x_4866_);
lean_ctor_set(v___x_4861_, 0, v___x_4863_);
v___x_4868_ = v___x_4861_;
goto v_reusejp_4867_;
}
else
{
lean_object* v_reuseFailAlloc_4869_; 
v_reuseFailAlloc_4869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4869_, 0, v___x_4863_);
lean_ctor_set(v_reuseFailAlloc_4869_, 1, v___x_4866_);
v___x_4868_ = v_reuseFailAlloc_4869_;
goto v_reusejp_4867_;
}
v_reusejp_4867_:
{
return v___x_4868_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___boxed(lean_object* v_inst_4875_, lean_object* v_inst_4876_, lean_object* v_snd_4877_, lean_object* v_inst_4878_, lean_object* v_s_4879_, lean_object* v_e_4880_){
_start:
{
lean_object* v_res_4881_; 
v_res_4881_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0(v_inst_4875_, v_inst_4876_, v_snd_4877_, v_inst_4878_, v_s_4879_, v_e_4880_);
lean_dec(v_inst_4878_);
lean_dec(v_snd_4877_);
return v_res_4881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1(lean_object* v_inst_4882_, lean_object* v_inst_4883_, lean_object* v_inst_4884_, lean_object* v_oldState_4885_, lean_object* v_newState_4886_, lean_object* v_x_4887_, lean_object* v_s_4888_){
_start:
{
lean_object* v_fst_4889_; lean_object* v_snd_4890_; lean_object* v_fst_4891_; lean_object* v___f_4892_; lean_object* v_newEntries_4893_; lean_object* v___x_4894_; 
v_fst_4889_ = lean_ctor_get(v_newState_4886_, 0);
lean_inc(v_fst_4889_);
v_snd_4890_ = lean_ctor_get(v_newState_4886_, 1);
lean_inc(v_snd_4890_);
lean_dec_ref(v_newState_4886_);
v_fst_4891_ = lean_ctor_get(v_oldState_4885_, 0);
v___f_4892_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_4892_, 0, v_inst_4882_);
lean_closure_set(v___f_4892_, 1, v_inst_4883_);
lean_closure_set(v___f_4892_, 2, v_snd_4890_);
lean_closure_set(v___f_4892_, 3, v_inst_4884_);
v_newEntries_4893_ = l_Lean_takeNewEntries___redArg(v_fst_4889_, v_fst_4891_);
v___x_4894_ = l_List_foldl___redArg(v___f_4892_, v_s_4888_, v_newEntries_4893_);
return v___x_4894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1___boxed(lean_object* v_inst_4895_, lean_object* v_inst_4896_, lean_object* v_inst_4897_, lean_object* v_oldState_4898_, lean_object* v_newState_4899_, lean_object* v_x_4900_, lean_object* v_s_4901_){
_start:
{
lean_object* v_res_4902_; 
v_res_4902_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1(v_inst_4895_, v_inst_4896_, v_inst_4897_, v_oldState_4898_, v_newState_4899_, v_x_4900_, v_s_4901_);
lean_dec(v_x_4900_);
lean_dec_ref(v_oldState_4898_);
return v_res_4902_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0(void){
_start:
{
lean_object* v___x_4903_; lean_object* v___x_4904_; 
v___x_4903_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0);
v___x_4904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4904_, 0, v___x_4903_);
return v___x_4904_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1(void){
_start:
{
lean_object* v___x_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; 
v___x_4905_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__0);
v___x_4906_ = lean_box(0);
v___x_4907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4907_, 0, v___x_4906_);
lean_ctor_set(v___x_4907_, 1, v___x_4905_);
return v___x_4907_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2(void){
_start:
{
lean_object* v___x_4908_; lean_object* v___x_4909_; 
v___x_4908_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__1);
v___x_4909_ = lean_alloc_closure((void*)(l_instMonadEIO___aux__5___boxed), 4, 3);
lean_closure_set(v___x_4909_, 0, lean_box(0));
lean_closure_set(v___x_4909_, 1, lean_box(0));
lean_closure_set(v___x_4909_, 2, v___x_4908_);
return v___x_4909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg(lean_object* v_inst_4921_, lean_object* v_inst_4922_, lean_object* v_inst_4923_){
_start:
{
lean_object* v___f_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; uint8_t v___x_4930_; lean_object* v___x_4931_; 
v___f_4925_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___lam__1___boxed), 7, 3);
lean_closure_set(v___f_4925_, 0, v_inst_4921_);
lean_closure_set(v___f_4925_, 1, v_inst_4922_);
lean_closure_set(v___f_4925_, 2, v_inst_4923_);
v___x_4926_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2, &l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__2);
v___x_4927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4927_, 0, v___f_4925_);
v___x_4928_ = lean_box(0);
v___x_4929_ = ((lean_object*)(l_Lean_Compiler_LCNF_CacheExtension_register___redArg___closed__8));
v___x_4930_ = 0;
v___x_4931_ = l_Lean_registerEnvExtension___redArg(v___x_4926_, v___x_4927_, v___x_4928_, v___x_4929_, v___x_4930_, v___x_4930_);
if (lean_ptr_tag(v___x_4931_) == 0)
{
lean_object* v_a_4932_; lean_object* v___x_4934_; uint8_t v_isShared_4935_; uint8_t v_isSharedCheck_4939_; 
v_a_4932_ = lean_ctor_get(v___x_4931_, 0);
v_isSharedCheck_4939_ = !lean_is_exclusive(v___x_4931_);
if (v_isSharedCheck_4939_ == 0)
{
v___x_4934_ = v___x_4931_;
v_isShared_4935_ = v_isSharedCheck_4939_;
goto v_resetjp_4933_;
}
else
{
lean_inc(v_a_4932_);
lean_dec(v___x_4931_);
v___x_4934_ = lean_box(0);
v_isShared_4935_ = v_isSharedCheck_4939_;
goto v_resetjp_4933_;
}
v_resetjp_4933_:
{
lean_object* v___x_4937_; 
if (v_isShared_4935_ == 0)
{
v___x_4937_ = v___x_4934_;
goto v_reusejp_4936_;
}
else
{
lean_object* v_reuseFailAlloc_4938_; 
v_reuseFailAlloc_4938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4938_, 0, v_a_4932_);
v___x_4937_ = v_reuseFailAlloc_4938_;
goto v_reusejp_4936_;
}
v_reusejp_4936_:
{
return v___x_4937_;
}
}
}
else
{
lean_object* v_a_4940_; lean_object* v___x_4942_; uint8_t v_isShared_4943_; uint8_t v_isSharedCheck_4947_; 
v_a_4940_ = lean_ctor_get(v___x_4931_, 0);
v_isSharedCheck_4947_ = !lean_is_exclusive(v___x_4931_);
if (v_isSharedCheck_4947_ == 0)
{
v___x_4942_ = v___x_4931_;
v_isShared_4943_ = v_isSharedCheck_4947_;
goto v_resetjp_4941_;
}
else
{
lean_inc(v_a_4940_);
lean_dec(v___x_4931_);
v___x_4942_ = lean_box(0);
v_isShared_4943_ = v_isSharedCheck_4947_;
goto v_resetjp_4941_;
}
v_resetjp_4941_:
{
lean_object* v___x_4945_; 
if (v_isShared_4943_ == 0)
{
v___x_4945_ = v___x_4942_;
goto v_reusejp_4944_;
}
else
{
lean_object* v_reuseFailAlloc_4946_; 
v_reuseFailAlloc_4946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4946_, 0, v_a_4940_);
v___x_4945_ = v_reuseFailAlloc_4946_;
goto v_reusejp_4944_;
}
v_reusejp_4944_:
{
return v___x_4945_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___redArg___boxed(lean_object* v_inst_4948_, lean_object* v_inst_4949_, lean_object* v_inst_4950_, lean_object* v_a_4951_){
_start:
{
lean_object* v_res_4952_; 
v_res_4952_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg(v_inst_4948_, v_inst_4949_, v_inst_4950_);
return v_res_4952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register(lean_object* v_00_u03b1_4953_, lean_object* v_00_u03b2_4954_, lean_object* v_inst_4955_, lean_object* v_inst_4956_, lean_object* v_inst_4957_){
_start:
{
lean_object* v___x_4959_; 
v___x_4959_ = l_Lean_Compiler_LCNF_CacheExtension_register___redArg(v_inst_4955_, v_inst_4956_, v_inst_4957_);
return v___x_4959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_register___boxed(lean_object* v_00_u03b1_4960_, lean_object* v_00_u03b2_4961_, lean_object* v_inst_4962_, lean_object* v_inst_4963_, lean_object* v_inst_4964_, lean_object* v_a_4965_){
_start:
{
lean_object* v_res_4966_; 
v_res_4966_ = l_Lean_Compiler_LCNF_CacheExtension_register(v_00_u03b1_4960_, v_00_u03b2_4961_, v_inst_4962_, v_inst_4963_, v_inst_4964_);
return v_res_4966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___lam__0(lean_object* v_a_4967_, lean_object* v_inst_4968_, lean_object* v_inst_4969_, lean_object* v_b_4970_, lean_object* v_x_4971_){
_start:
{
lean_object* v_fst_4972_; lean_object* v_snd_4973_; lean_object* v___x_4975_; uint8_t v_isShared_4976_; uint8_t v_isSharedCheck_4982_; 
v_fst_4972_ = lean_ctor_get(v_x_4971_, 0);
v_snd_4973_ = lean_ctor_get(v_x_4971_, 1);
v_isSharedCheck_4982_ = !lean_is_exclusive(v_x_4971_);
if (v_isSharedCheck_4982_ == 0)
{
v___x_4975_ = v_x_4971_;
v_isShared_4976_ = v_isSharedCheck_4982_;
goto v_resetjp_4974_;
}
else
{
lean_inc(v_snd_4973_);
lean_inc(v_fst_4972_);
lean_dec(v_x_4971_);
v___x_4975_ = lean_box(0);
v_isShared_4976_ = v_isSharedCheck_4982_;
goto v_resetjp_4974_;
}
v_resetjp_4974_:
{
lean_object* v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4980_; 
lean_inc(v_a_4967_);
v___x_4977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4977_, 0, v_a_4967_);
lean_ctor_set(v___x_4977_, 1, v_fst_4972_);
v___x_4978_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_4968_, v_inst_4969_, v_snd_4973_, v_a_4967_, v_b_4970_);
if (v_isShared_4976_ == 0)
{
lean_ctor_set(v___x_4975_, 1, v___x_4978_);
lean_ctor_set(v___x_4975_, 0, v___x_4977_);
v___x_4980_ = v___x_4975_;
goto v_reusejp_4979_;
}
else
{
lean_object* v_reuseFailAlloc_4981_; 
v_reuseFailAlloc_4981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4981_, 0, v___x_4977_);
lean_ctor_set(v_reuseFailAlloc_4981_, 1, v___x_4978_);
v___x_4980_ = v_reuseFailAlloc_4981_;
goto v_reusejp_4979_;
}
v_reusejp_4979_:
{
return v___x_4980_;
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0(void){
_start:
{
lean_object* v___x_4983_; lean_object* v___x_4984_; 
v___x_4983_ = lean_obj_once(&l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0, &l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0_once, _init_l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___closed__0);
v___x_4984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4984_, 0, v___x_4983_);
return v___x_4984_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1(void){
_start:
{
lean_object* v___x_4985_; lean_object* v___x_4986_; 
v___x_4985_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0, &l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__0);
v___x_4986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4986_, 0, v___x_4985_);
lean_ctor_set(v___x_4986_, 1, v___x_4985_);
return v___x_4986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(lean_object* v_inst_4987_, lean_object* v_inst_4988_, lean_object* v_ext_4989_, lean_object* v_a_4990_, lean_object* v_b_4991_, lean_object* v_a_4992_){
_start:
{
lean_object* v___f_4994_; lean_object* v___x_4995_; lean_object* v_env_4996_; lean_object* v_nextMacroScope_4997_; lean_object* v_ngen_4998_; lean_object* v_auxDeclNGen_4999_; lean_object* v_traceState_5000_; lean_object* v_recordedDeps_5001_; lean_object* v_messages_5002_; lean_object* v_infoState_5003_; lean_object* v_snapshotTasks_5004_; lean_object* v___x_5006_; uint8_t v_isShared_5007_; uint8_t v_isSharedCheck_5024_; 
v___f_4994_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___lam__0), 5, 4);
lean_closure_set(v___f_4994_, 0, v_a_4990_);
lean_closure_set(v___f_4994_, 1, v_inst_4987_);
lean_closure_set(v___f_4994_, 2, v_inst_4988_);
lean_closure_set(v___f_4994_, 3, v_b_4991_);
v___x_4995_ = lean_st_ref_take(v_a_4992_);
v_env_4996_ = lean_ctor_get(v___x_4995_, 0);
v_nextMacroScope_4997_ = lean_ctor_get(v___x_4995_, 1);
v_ngen_4998_ = lean_ctor_get(v___x_4995_, 2);
v_auxDeclNGen_4999_ = lean_ctor_get(v___x_4995_, 3);
v_traceState_5000_ = lean_ctor_get(v___x_4995_, 4);
v_recordedDeps_5001_ = lean_ctor_get(v___x_4995_, 6);
v_messages_5002_ = lean_ctor_get(v___x_4995_, 7);
v_infoState_5003_ = lean_ctor_get(v___x_4995_, 8);
v_snapshotTasks_5004_ = lean_ctor_get(v___x_4995_, 9);
v_isSharedCheck_5024_ = !lean_is_exclusive(v___x_4995_);
if (v_isSharedCheck_5024_ == 0)
{
lean_object* v_unused_5025_; 
v_unused_5025_ = lean_ctor_get(v___x_4995_, 5);
lean_dec(v_unused_5025_);
v___x_5006_ = v___x_4995_;
v_isShared_5007_ = v_isSharedCheck_5024_;
goto v_resetjp_5005_;
}
else
{
lean_inc(v_snapshotTasks_5004_);
lean_inc(v_infoState_5003_);
lean_inc(v_messages_5002_);
lean_inc(v_recordedDeps_5001_);
lean_inc(v_traceState_5000_);
lean_inc(v_auxDeclNGen_4999_);
lean_inc(v_ngen_4998_);
lean_inc(v_nextMacroScope_4997_);
lean_inc(v_env_4996_);
lean_dec(v___x_4995_);
v___x_5006_ = lean_box(0);
v_isShared_5007_ = v_isSharedCheck_5024_;
goto v_resetjp_5005_;
}
v_resetjp_5005_:
{
lean_object* v_asyncMode_5008_; uint8_t v_logWrites_5009_; lean_object* v___x_5010_; lean_object* v___y_5012_; lean_object* v___x_5019_; uint8_t v___x_5020_; 
v_asyncMode_5008_ = lean_ctor_get(v_ext_4989_, 2);
lean_inc(v_asyncMode_5008_);
v_logWrites_5009_ = lean_ctor_get_uint8(v_ext_4989_, sizeof(void*)*6);
v___x_5010_ = lean_box(0);
v___x_5019_ = lean_box(0);
v___x_5020_ = 1;
if (v_logWrites_5009_ == 0)
{
lean_object* v___x_5021_; 
v___x_5021_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_ext_4989_, v_env_4996_, v___f_4994_, v_asyncMode_5008_, v___x_5019_, v___x_5020_);
lean_dec(v_asyncMode_5008_);
v___y_5012_ = v___x_5021_;
goto v___jp_5011_;
}
else
{
lean_object* v___x_5022_; lean_object* v___x_5023_; 
lean_inc_ref(v_ext_4989_);
v___x_5022_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_ext_4989_, v_env_4996_);
lean_dec_ref(v_env_4996_);
v___x_5023_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_ext_4989_, v___x_5022_, v___f_4994_, v_asyncMode_5008_, v___x_5019_, v___x_5020_);
lean_dec(v_asyncMode_5008_);
v___y_5012_ = v___x_5023_;
goto v___jp_5011_;
}
v___jp_5011_:
{
lean_object* v___x_5013_; lean_object* v___x_5015_; 
v___x_5013_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1, &l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___closed__1);
if (v_isShared_5007_ == 0)
{
lean_ctor_set(v___x_5006_, 5, v___x_5013_);
lean_ctor_set(v___x_5006_, 0, v___y_5012_);
v___x_5015_ = v___x_5006_;
goto v_reusejp_5014_;
}
else
{
lean_object* v_reuseFailAlloc_5018_; 
v_reuseFailAlloc_5018_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5018_, 0, v___y_5012_);
lean_ctor_set(v_reuseFailAlloc_5018_, 1, v_nextMacroScope_4997_);
lean_ctor_set(v_reuseFailAlloc_5018_, 2, v_ngen_4998_);
lean_ctor_set(v_reuseFailAlloc_5018_, 3, v_auxDeclNGen_4999_);
lean_ctor_set(v_reuseFailAlloc_5018_, 4, v_traceState_5000_);
lean_ctor_set(v_reuseFailAlloc_5018_, 5, v___x_5013_);
lean_ctor_set(v_reuseFailAlloc_5018_, 6, v_recordedDeps_5001_);
lean_ctor_set(v_reuseFailAlloc_5018_, 7, v_messages_5002_);
lean_ctor_set(v_reuseFailAlloc_5018_, 8, v_infoState_5003_);
lean_ctor_set(v_reuseFailAlloc_5018_, 9, v_snapshotTasks_5004_);
v___x_5015_ = v_reuseFailAlloc_5018_;
goto v_reusejp_5014_;
}
v_reusejp_5014_:
{
lean_object* v___x_5016_; lean_object* v___x_5017_; 
v___x_5016_ = lean_st_ref_put(v_a_4992_, v___x_5015_);
v___x_5017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5017_, 0, v___x_5010_);
return v___x_5017_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___redArg___boxed(lean_object* v_inst_5026_, lean_object* v_inst_5027_, lean_object* v_ext_5028_, lean_object* v_a_5029_, lean_object* v_b_5030_, lean_object* v_a_5031_, lean_object* v_a_5032_){
_start:
{
lean_object* v_res_5033_; 
v_res_5033_ = l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(v_inst_5026_, v_inst_5027_, v_ext_5028_, v_a_5029_, v_b_5030_, v_a_5031_);
lean_dec(v_a_5031_);
return v_res_5033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert(lean_object* v_00_u03b1_5034_, lean_object* v_00_u03b2_5035_, lean_object* v_inst_5036_, lean_object* v_inst_5037_, lean_object* v_inst_5038_, lean_object* v_ext_5039_, lean_object* v_a_5040_, lean_object* v_b_5041_, lean_object* v_a_5042_, lean_object* v_a_5043_){
_start:
{
lean_object* v___x_5045_; 
v___x_5045_ = l_Lean_Compiler_LCNF_CacheExtension_insert___redArg(v_inst_5036_, v_inst_5037_, v_ext_5039_, v_a_5040_, v_b_5041_, v_a_5043_);
return v___x_5045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_insert___boxed(lean_object* v_00_u03b1_5046_, lean_object* v_00_u03b2_5047_, lean_object* v_inst_5048_, lean_object* v_inst_5049_, lean_object* v_inst_5050_, lean_object* v_ext_5051_, lean_object* v_a_5052_, lean_object* v_b_5053_, lean_object* v_a_5054_, lean_object* v_a_5055_, lean_object* v_a_5056_){
_start:
{
lean_object* v_res_5057_; 
v_res_5057_ = l_Lean_Compiler_LCNF_CacheExtension_insert(v_00_u03b1_5046_, v_00_u03b2_5047_, v_inst_5048_, v_inst_5049_, v_inst_5050_, v_ext_5051_, v_a_5052_, v_b_5053_, v_a_5054_, v_a_5055_);
lean_dec(v_a_5055_);
lean_dec_ref(v_a_5054_);
lean_dec(v_inst_5050_);
return v_res_5057_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_5058_; 
v___x_5058_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_5058_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1(void){
_start:
{
lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; 
v___x_5059_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0, &l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__0);
v___x_5060_ = lean_box(0);
v___x_5061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5061_, 0, v___x_5060_);
lean_ctor_set(v___x_5061_, 1, v___x_5059_);
return v___x_5061_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(lean_object* v_inst_5062_, lean_object* v_inst_5063_, lean_object* v_ext_5064_, lean_object* v_a_5065_, lean_object* v_a_5066_){
_start:
{
lean_object* v___x_5068_; lean_object* v___x_5069_; lean_object* v_env_5070_; lean_object* v_asyncMode_5071_; lean_object* v___x_5072_; uint8_t v___x_5073_; lean_object* v___x_5074_; lean_object* v_snd_5075_; lean_object* v___x_5076_; lean_object* v___x_5077_; 
v___x_5068_ = lean_obj_once(&l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1, &l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___closed__1);
v___x_5069_ = lean_st_ref_get(v_a_5066_);
v_env_5070_ = lean_ctor_get(v___x_5069_, 0);
lean_inc_ref(v_env_5070_);
lean_dec(v___x_5069_);
v_asyncMode_5071_ = lean_ctor_get(v_ext_5064_, 2);
v___x_5072_ = lean_box(0);
v___x_5073_ = 0;
v___x_5074_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_5068_, v_ext_5064_, v_env_5070_, v_asyncMode_5071_, v___x_5072_, v___x_5073_);
lean_dec_ref(v_env_5070_);
v_snd_5075_ = lean_ctor_get(v___x_5074_, 1);
lean_inc(v_snd_5075_);
lean_dec(v___x_5074_);
v___x_5076_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_5062_, v_inst_5063_, v_snd_5075_, v_a_5065_);
lean_dec(v_snd_5075_);
v___x_5077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5077_, 0, v___x_5076_);
return v___x_5077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg___boxed(lean_object* v_inst_5078_, lean_object* v_inst_5079_, lean_object* v_ext_5080_, lean_object* v_a_5081_, lean_object* v_a_5082_, lean_object* v_a_5083_){
_start:
{
lean_object* v_res_5084_; 
v_res_5084_ = l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(v_inst_5078_, v_inst_5079_, v_ext_5080_, v_a_5081_, v_a_5082_);
lean_dec(v_a_5082_);
lean_dec_ref(v_ext_5080_);
return v_res_5084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f(lean_object* v_00_u03b1_5085_, lean_object* v_00_u03b2_5086_, lean_object* v_inst_5087_, lean_object* v_inst_5088_, lean_object* v_inst_5089_, lean_object* v_ext_5090_, lean_object* v_a_5091_, lean_object* v_a_5092_, lean_object* v_a_5093_){
_start:
{
lean_object* v___x_5095_; 
v___x_5095_ = l_Lean_Compiler_LCNF_CacheExtension_find_x3f___redArg(v_inst_5087_, v_inst_5088_, v_ext_5090_, v_a_5091_, v_a_5093_);
return v___x_5095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CacheExtension_find_x3f___boxed(lean_object* v_00_u03b1_5096_, lean_object* v_00_u03b2_5097_, lean_object* v_inst_5098_, lean_object* v_inst_5099_, lean_object* v_inst_5100_, lean_object* v_ext_5101_, lean_object* v_a_5102_, lean_object* v_a_5103_, lean_object* v_a_5104_, lean_object* v_a_5105_){
_start:
{
lean_object* v_res_5106_; 
v_res_5106_ = l_Lean_Compiler_LCNF_CacheExtension_find_x3f(v_00_u03b1_5096_, v_00_u03b2_5097_, v_inst_5098_, v_inst_5099_, v_inst_5100_, v_ext_5101_, v_a_5102_, v_a_5103_, v_a_5104_);
lean_dec(v_a_5104_);
lean_dec_ref(v_a_5103_);
lean_dec_ref(v_ext_5101_);
lean_dec(v_inst_5100_);
return v_res_5106_;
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
