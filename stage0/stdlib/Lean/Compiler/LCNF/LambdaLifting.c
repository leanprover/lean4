// Lean compiler output
// Module: Lean.Compiler.LCNF.LambdaLifting
// Imports: public import Lean.Compiler.LCNF.Closure public import Lean.Compiler.LCNF.MonadScope public import Lean.Compiler.LCNF.Level public import Lean.Compiler.LCNF.AuxDeclCache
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_Code_size(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg(lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getDeclAt_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Closure_collectFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Closure_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeCode(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkForallParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_setLevelParams(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_cacheAuxDecl___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_save(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t l_Lean_isInstanceReducibleCore(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Decl_inlineable___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_hasInstParam(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_hasInstParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_shouldLift___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_shouldLift___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_shouldLift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_shouldLift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go_spec__0(size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LambdaLifting_visitFunDecl_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LambdaLifting_visitFunDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_visitCode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_visitFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_visitFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_visitCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_LambdaLifting_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_LambdaLifting_visitCode___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_LambdaLifting_main___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_LambdaLifting_main___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_main(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_main___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Decl_lambdaLifting___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_lambdaLifting___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_lambdaLifting___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Decl_lambdaLifting___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Decl_lambdaLifting___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_lambdaLifting___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_lambdaLifting___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_lambdaLifting(lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_lambdaLifting___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_lam"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 101, 74, 224, 114, 167, 47, 177)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_lambdaLifting___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_lambdaLifting___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_lambdaLifting___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_lambdaLifting___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Compiler_LCNF_lambdaLifting___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_lambdaLifting___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_lambdaLifting___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "lambdaLifting"};
static const lean_object* l_Lean_Compiler_LCNF_lambdaLifting___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_lambdaLifting___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_lambdaLifting___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_lambdaLifting___closed__1_value),LEAN_SCALAR_PTR_LITERAL(158, 207, 174, 138, 100, 9, 104, 199)}};
static const lean_object* l_Lean_Compiler_LCNF_lambdaLifting___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_lambdaLifting___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_lambdaLifting___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_lambdaLifting___closed__2_value),((lean_object*)&l_Lean_Compiler_LCNF_lambdaLifting___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_lambdaLifting___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_lambdaLifting___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_lambdaLifting = (const lean_object*)&l_Lean_Compiler_LCNF_lambdaLifting___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_elam"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(105, 56, 62, 57, 79, 158, 214, 10)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eagerLambdaLifting___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eagerLambdaLifting___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_eagerLambdaLifting___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "eagerLambdaLifting"};
static const lean_object* l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__1_value),LEAN_SCALAR_PTR_LITERAL(122, 243, 150, 143, 215, 86, 241, 229)}};
static const lean_object* l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__2_value),((lean_object*)&l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_eagerLambdaLifting = (const lean_object*)&l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_eagerLambdaLifting___closed__1_value),LEAN_SCALAR_PTR_LITERAL(228, 70, 220, 104, 162, 210, 125, 97)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LambdaLifting"};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 21, 0, 27, 3, 212, 3, 122)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(163, 13, 234, 200, 11, 197, 96, 251)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(238, 32, 36, 94, 50, 116, 19, 243)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(204, 242, 185, 198, 185, 239, 80, 121)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(13, 169, 100, 165, 204, 233, 0, 114)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(228, 11, 57, 42, 15, 159, 79, 187)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(237, 155, 229, 202, 99, 104, 232, 139)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(88, 255, 214, 176, 226, 120, 65, 163)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(114, 193, 88, 177, 192, 62, 195, 60)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(179, 53, 124, 193, 137, 72, 184, 45)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(136, 170, 56, 81, 179, 20, 255, 76)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_lambdaLifting___closed__1_value),LEAN_SCALAR_PTR_LITERAL(96, 54, 226, 25, 136, 9, 133, 35)}};
static const lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0___redArg(lean_object* v_as_1_, size_t v_i_2_, size_t v_stop_3_, lean_object* v___y_4_){
_start:
{
uint8_t v___x_6_; 
v___x_6_ = lean_usize_dec_eq(v_i_2_, v_stop_3_);
if (v___x_6_ == 0)
{
lean_object* v___x_7_; lean_object* v_type_8_; uint8_t v___x_9_; lean_object* v___y_10_; uint8_t v___y_11_; 
v___x_7_ = lean_array_uget_borrowed(v_as_1_, v_i_2_);
v_type_8_ = lean_ctor_get(v___x_7_, 2);
v___x_9_ = 1;
lean_inc_ref(v_type_8_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg(v_type_8_, v___y_4_);
v___y_10_ = _res.v0;
v___y_11_ = _res.v1;
}
if (v___y_11_ == 0)
{
if (!lean_is_scalar(v___y_10_))
{
uint8_t v_tag_16_; lean_object* v___x_17_; 
lean_dec_ref_known(v___y_10_, 1);
v_tag_16_ = 0;
v___x_17_ = lean_box(v___x_9_);
struct lean_results_1 _res = {v___x_17_, v_tag_16_};
return _res;
}
else
{
size_t v___x_12_; size_t v___x_13_; 
v___x_12_ = ((size_t)1ULL);
v___x_13_ = lean_usize_add(v_i_2_, v___x_12_);
v_i_2_ = v___x_13_;
goto _start;
}
}
else
{
uint8_t v_tag_18_; 
v_tag_18_ = 1;
struct lean_results_1 _res = {v___y_10_, v_tag_18_};
return _res;
}
}
else
{
uint8_t v___x_19_; uint8_t v_tag_20_; lean_object* v___x_21_; 
v___x_19_ = 0;
v_tag_20_ = 0;
v___x_21_ = lean_box(v___x_19_);
struct lean_results_1 _res = {v___x_21_, v_tag_20_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0___redArg___boxed(lean_object* v_as_22_, lean_object* v_i_23_, lean_object* v_stop_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
size_t v_i_boxed_27_; size_t v_stop_boxed_28_; lean_object* v_res_29_; 
v_i_boxed_27_ = lean_unbox_usize(v_i_23_);
lean_dec(v_i_23_);
v_stop_boxed_28_ = lean_unbox_usize(v_stop_24_);
lean_dec(v_stop_24_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0___redArg(v_as_22_, v_i_boxed_27_, v_stop_boxed_28_, v___y_25_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_25_);
lean_dec_ref(v_as_22_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_hasInstParam(lean_object* v_decl_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_){
_start:
{
lean_object* v_params_36_; lean_object* v___x_37_; lean_object* v___x_38_; uint8_t v___x_39_; 
v_params_36_ = lean_ctor_get(v_decl_30_, 2);
v___x_37_ = lean_unsigned_to_nat(0u);
v___x_38_ = lean_array_get_size(v_params_36_);
v___x_39_ = lean_nat_dec_lt(v___x_37_, v___x_38_);
if (v___x_39_ == 0)
{
uint8_t v_tag_40_; lean_object* v___x_41_; 
v_tag_40_ = 0;
v___x_41_ = lean_box(v___x_39_);
struct lean_results_1 _res = {v___x_41_, v_tag_40_};
return _res;
}
else
{
if (v___x_39_ == 0)
{
uint8_t v_tag_42_; lean_object* v___x_43_; 
v_tag_42_ = 0;
v___x_43_ = lean_box(v___x_39_);
struct lean_results_1 _res = {v___x_43_, v_tag_42_};
return _res;
}
else
{
size_t v___x_44_; size_t v___x_45_; 
v___x_44_ = ((size_t)0ULL);
v___x_45_ = lean_usize_of_nat(v___x_38_);
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0___redArg(v_params_36_, v___x_44_, v___x_45_, v_a_34_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_hasInstParam___boxed(lean_object* v_decl_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_){
_start:
{
lean_object* v_res_54_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_hasInstParam(v_decl_48_, v_a_49_, v_a_50_, v_a_51_, v_a_52_);
v_res_54_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_54_, 0, _res.v0);
}
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec_ref(v_decl_48_);
return v_res_54_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0(lean_object* v_as_55_, size_t v_i_56_, size_t v_stop_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0___redArg(v_as_55_, v_i_56_, v_stop_57_, v___y_61_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0___boxed(lean_object* v_as_65_, lean_object* v_i_66_, lean_object* v_stop_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_){
_start:
{
size_t v_i_boxed_73_; size_t v_stop_boxed_74_; lean_object* v_res_75_; 
v_i_boxed_73_ = lean_unbox_usize(v_i_66_);
lean_dec(v_i_66_);
v_stop_boxed_74_ = lean_unbox_usize(v_stop_67_);
lean_dec(v_stop_67_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_LambdaLifting_hasInstParam_spec__0(v_as_65_, v_i_boxed_73_, v_stop_boxed_74_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v___y_71_);
lean_dec_ref(v___y_70_);
lean_dec(v___y_69_);
lean_dec_ref(v___y_68_);
lean_dec_ref(v_as_65_);
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_shouldLift___redArg(lean_object* v_decl_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_){
_start:
{
lean_object* v_value_83_; uint8_t v_liftInstParamOnly_84_; lean_object* v_minSize_85_; uint8_t v___x_86_; lean_object* v___x_87_; uint8_t v___x_88_; 
v_value_83_ = lean_ctor_get(v_decl_76_, 4);
v_liftInstParamOnly_84_ = lean_ctor_get_uint8(v_a_77_, sizeof(void*)*3);
v_minSize_85_ = lean_ctor_get(v_a_77_, 2);
v___x_86_ = 0;
v___x_87_ = l_Lean_Compiler_LCNF_Code_size(v___x_86_, v_value_83_);
v___x_88_ = lean_nat_dec_lt(v___x_87_, v_minSize_85_);
lean_dec(v___x_87_);
if (v___x_88_ == 0)
{
if (v_liftInstParamOnly_84_ == 0)
{
uint8_t v___x_89_; uint8_t v_tag_90_; lean_object* v___x_91_; 
v___x_89_ = 1;
v_tag_90_ = 0;
v___x_91_ = lean_box(v___x_89_);
struct lean_results_1 _res = {v___x_91_, v_tag_90_};
return _res;
}
else
{
return l_Lean_Compiler_LCNF_LambdaLifting_hasInstParam(v_decl_76_, v_a_78_, v_a_79_, v_a_80_, v_a_81_);
}
}
else
{
uint8_t v___x_94_; uint8_t v_tag_95_; lean_object* v___x_96_; 
v___x_94_ = 0;
v_tag_95_ = 0;
v___x_96_ = lean_box(v___x_94_);
struct lean_results_1 _res = {v___x_96_, v_tag_95_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_shouldLift___redArg___boxed(lean_object* v_decl_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
lean_object* v_res_104_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_shouldLift___redArg(v_decl_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_);
v_res_104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_104_, 0, _res.v0);
}
lean_dec(v_a_102_);
lean_dec_ref(v_a_101_);
lean_dec(v_a_100_);
lean_dec_ref(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec_ref(v_decl_97_);
return v_res_104_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_shouldLift(lean_object* v_decl_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_){
_start:
{
return l_Lean_Compiler_LCNF_LambdaLifting_shouldLift___redArg(v_decl_105_, v_a_106_, v_a_109_, v_a_110_, v_a_111_, v_a_112_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_shouldLift___boxed(lean_object* v_decl_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_){
_start:
{
lean_object* v_res_125_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_shouldLift(v_decl_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_);
v_res_125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_125_, 0, _res.v0);
}
lean_dec(v_a_123_);
lean_dec_ref(v_a_122_);
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
lean_dec(v_a_119_);
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec_ref(v_decl_116_);
return v_res_125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName___redArg(lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_){
_start:
{
lean_object* v___x_132_; lean_object* v_decls_133_; lean_object* v_nextIdx_134_; lean_object* v___x_136_; uint8_t v_isShared_137_; uint8_t v_isSharedCheck_160_; 
v___x_132_ = lean_st_ref_take(v_a_127_);
v_decls_133_ = lean_ctor_get(v___x_132_, 0);
v_nextIdx_134_ = lean_ctor_get(v___x_132_, 1);
v_isSharedCheck_160_ = !lean_is_exclusive(v___x_132_);
if (v_isSharedCheck_160_ == 0)
{
v___x_136_ = v___x_132_;
v_isShared_137_ = v_isSharedCheck_160_;
goto v_resetjp_135_;
}
else
{
lean_inc(v_nextIdx_134_);
lean_inc(v_decls_133_);
lean_dec(v___x_132_);
v___x_136_ = lean_box(0);
v_isShared_137_ = v_isSharedCheck_160_;
goto v_resetjp_135_;
}
v_resetjp_135_:
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_138_ = lean_unsigned_to_nat(1u);
v___x_139_ = lean_nat_add(v_nextIdx_134_, v___x_138_);
if (v_isShared_137_ == 0)
{
lean_ctor_set(v___x_136_, 1, v___x_139_);
v___x_141_ = v___x_136_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_decls_133_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v___x_139_);
v___x_141_ = v_reuseFailAlloc_159_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
lean_object* v___x_142_; lean_object* v_mainDecl_143_; lean_object* v_toSignature_144_; lean_object* v_suffix_145_; lean_object* v_name_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___y_149_; uint8_t v___y_150_; 
v___x_142_ = lean_st_ref_put(v_a_127_, v___x_141_);
v_mainDecl_143_ = lean_ctor_get(v_a_126_, 1);
v_toSignature_144_ = lean_ctor_get(v_mainDecl_143_, 0);
v_suffix_145_ = lean_ctor_get(v_a_126_, 0);
v_name_146_ = lean_ctor_get(v_toSignature_144_, 0);
lean_inc(v_suffix_145_);
v___x_147_ = lean_name_append_index_after(v_suffix_145_, v_nextIdx_134_);
lean_inc(v_name_146_);
v___x_148_ = l_Lean_Name_append(v_name_146_, v___x_147_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_128_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
if (v___y_150_ == 0)
{
uint8_t v___x_151_; lean_object* v___y_152_; uint8_t v___y_153_; 
v___x_151_ = lean_unbox(v___y_149_);
lean_dec(v___y_149_);
lean_inc(v___x_148_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclAt_x3f(v___x_148_, v___x_151_, v_a_129_, v_a_130_);
v___y_152_ = _res.v0;
v___y_153_ = _res.v1;
}
if (v___y_153_ == 0)
{
if (lean_obj_tag(v___y_152_) == 1)
{
lean_dec_ref_known(v___y_152_, 1);
lean_dec(v___x_148_);
goto _start;
}
else
{
uint8_t v_tag_156_; 
lean_dec(v___y_152_);
v_tag_156_ = 0;
struct lean_results_1 _res = {v___x_148_, v_tag_156_};
return _res;
}
}
else
{
uint8_t v_tag_157_; 
lean_dec(v___x_148_);
v_tag_157_ = 1;
struct lean_results_1 _res = {v___y_152_, v_tag_157_};
return _res;
}
}
else
{
uint8_t v_tag_158_; 
lean_dec(v___x_148_);
v_tag_158_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_158_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName___redArg___boxed(lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName___redArg(v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v_a_165_);
lean_dec_ref(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
return v_res_167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName(lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_){
_start:
{
return l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName___redArg(v_a_168_, v_a_169_, v_a_171_, v_a_173_, v_a_174_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName___boxed(lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_){
_start:
{
lean_object* v_res_186_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName(v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_);
v_res_186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_186_, 0, _res.v0);
}
lean_dec(v_a_184_);
lean_dec_ref(v_a_183_);
lean_dec(v_a_182_);
lean_dec_ref(v_a_181_);
lean_dec(v_a_180_);
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
return v_res_186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___redArg(lean_object* v_decl_187_, lean_object* v_value_188_, lean_object* v_a_189_){
_start:
{
lean_object* v_fvarId_191_; lean_object* v_binderName_192_; lean_object* v_type_193_; uint8_t v___x_194_; lean_object* v_declNew_195_; lean_object* v___x_196_; lean_object* v_lctx_197_; lean_object* v_nextIdx_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_212_; 
v_fvarId_191_ = lean_ctor_get(v_decl_187_, 0);
v_binderName_192_ = lean_ctor_get(v_decl_187_, 1);
v_type_193_ = lean_ctor_get(v_decl_187_, 3);
v___x_194_ = 0;
lean_inc_ref(v_type_193_);
lean_inc(v_binderName_192_);
lean_inc(v_fvarId_191_);
v_declNew_195_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_declNew_195_, 0, v_fvarId_191_);
lean_ctor_set(v_declNew_195_, 1, v_binderName_192_);
lean_ctor_set(v_declNew_195_, 2, v_type_193_);
lean_ctor_set(v_declNew_195_, 3, v_value_188_);
v___x_196_ = lean_st_ref_take(v_a_189_);
v_lctx_197_ = lean_ctor_get(v___x_196_, 0);
v_nextIdx_198_ = lean_ctor_get(v___x_196_, 1);
v_isSharedCheck_212_ = !lean_is_exclusive(v___x_196_);
if (v_isSharedCheck_212_ == 0)
{
v___x_200_ = v___x_196_;
v_isShared_201_ = v_isSharedCheck_212_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_nextIdx_198_);
lean_inc(v_lctx_197_);
lean_dec(v___x_196_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_212_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_202_; lean_object* v___x_204_; 
lean_inc_ref(v_declNew_195_);
v___x_202_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_194_, v_lctx_197_, v_declNew_195_);
if (v_isShared_201_ == 0)
{
lean_ctor_set(v___x_200_, 0, v___x_202_);
v___x_204_ = v___x_200_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v___x_202_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v_nextIdx_198_);
v___x_204_ = v_reuseFailAlloc_211_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
lean_object* v___x_205_; uint8_t v___x_206_; lean_object* v___y_207_; uint8_t v___y_208_; 
v___x_205_ = lean_st_ref_put(v_a_189_, v___x_204_);
v___x_206_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v___x_194_, v_decl_187_, v___x_206_, v_a_189_);
v___y_207_ = _res.v0;
v___y_208_ = _res.v1;
}
if (v___y_208_ == 0)
{
uint8_t v_tag_209_; 
lean_dec(v___y_207_);
v_tag_209_ = 0;
struct lean_results_1 _res = {v_declNew_195_, v_tag_209_};
return _res;
}
else
{
uint8_t v_tag_210_; 
lean_dec_ref_known(v_declNew_195_, 4);
v_tag_210_ = 1;
struct lean_results_1 _res = {v___y_207_, v_tag_210_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___redArg___boxed(lean_object* v_decl_213_, lean_object* v_value_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v_res_217_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___redArg(v_decl_213_, v_value_214_, v_a_215_);
v_res_217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_217_, 0, _res.v0);
}
lean_dec(v_a_215_);
lean_dec_ref(v_decl_213_);
return v_res_217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl(lean_object* v_decl_218_, lean_object* v_value_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
return l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___redArg(v_decl_218_, v_value_219_, v_a_224_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___boxed(lean_object* v_decl_230_, lean_object* v_value_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl(v_decl_230_, v_value_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v_a_238_);
lean_dec_ref(v_a_237_);
lean_dec(v_a_236_);
lean_dec_ref(v_a_235_);
lean_dec(v_a_234_);
lean_dec(v_a_233_);
lean_dec_ref(v_a_232_);
lean_dec_ref(v_decl_230_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go_spec__0(size_t v_sz_241_, size_t v_i_242_, lean_object* v_bs_243_, uint8_t v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_){
_start:
{
uint8_t v___x_251_; 
v___x_251_ = lean_usize_dec_lt(v_i_242_, v_sz_241_);
if (v___x_251_ == 0)
{
uint8_t v_tag_252_; 
v_tag_252_ = 0;
struct lean_results_1 _res = {v_bs_243_, v_tag_252_};
return _res;
}
else
{
uint8_t v___x_253_; lean_object* v_v_254_; lean_object* v___x_255_; lean_object* v_bs_x27_256_; lean_object* v___y_257_; uint8_t v___y_258_; 
v___x_253_ = 0;
v_v_254_ = lean_array_uget(v_bs_243_, v_i_242_);
v___x_255_ = lean_unsigned_to_nat(0u);
v_bs_x27_256_ = lean_array_uset(v_bs_243_, v_i_242_, v___x_255_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeParam(v___x_253_, v_v_254_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_);
v___y_257_ = _res.v0;
v___y_258_ = _res.v1;
}
if (v___y_258_ == 0)
{
size_t v___x_259_; size_t v___x_260_; lean_object* v___x_261_; 
v___x_259_ = ((size_t)1ULL);
v___x_260_ = lean_usize_add(v_i_242_, v___x_259_);
v___x_261_ = lean_array_uset(v_bs_x27_256_, v_i_242_, v___y_257_);
v_i_242_ = v___x_260_;
v_bs_243_ = v___x_261_;
goto _start;
}
else
{
uint8_t v_tag_264_; 
lean_dec_ref(v_bs_x27_256_);
v_tag_264_ = 1;
struct lean_results_1 _res = {v___y_257_, v_tag_264_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go_spec__0___boxed(lean_object* v_sz_265_, lean_object* v_i_266_, lean_object* v_bs_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
size_t v_sz_boxed_275_; size_t v_i_boxed_276_; uint8_t v___y_1946__boxed_277_; lean_object* v_res_278_; 
v_sz_boxed_275_ = lean_unbox_usize(v_sz_265_);
lean_dec(v_sz_265_);
v_i_boxed_276_ = lean_unbox_usize(v_i_266_);
lean_dec(v_i_266_);
v___y_1946__boxed_277_ = lean_unbox(v___y_268_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go_spec__0(v_sz_boxed_275_, v_i_boxed_276_, v_bs_267_, v___y_1946__boxed_277_, v___y_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_);
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
lean_dec(v___y_273_);
lean_dec_ref(v___y_272_);
lean_dec(v___y_271_);
lean_dec_ref(v___y_270_);
lean_dec(v___y_269_);
return v_res_278_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go(lean_object* v_closure_279_, lean_object* v_decl_280_, lean_object* v_nameNew_281_, uint8_t v_safe_282_, lean_object* v_inlineAttr_x3f_283_, uint8_t v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_){
_start:
{
uint8_t v___x_291_; size_t v_sz_292_; size_t v___x_293_; lean_object* v___y_294_; uint8_t v___y_295_; 
v___x_291_ = 0;
v_sz_292_ = lean_array_size(v_closure_279_);
v___x_293_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go_spec__0(v_sz_292_, v___x_293_, v_closure_279_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
if (v___y_295_ == 0)
{
lean_object* v_params_296_; lean_object* v_value_297_; size_t v_sz_298_; lean_object* v___y_299_; uint8_t v___y_300_; 
v_params_296_ = lean_ctor_get(v_decl_280_, 2);
lean_inc_ref(v_params_296_);
v_value_297_ = lean_ctor_get(v_decl_280_, 4);
lean_inc_ref(v_value_297_);
lean_dec_ref(v_decl_280_);
v_sz_298_ = lean_array_size(v_params_296_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go_spec__0(v_sz_298_, v___x_293_, v_params_296_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
if (v___y_300_ == 0)
{
lean_object* v___x_301_; lean_object* v___y_302_; uint8_t v___y_303_; 
v___x_301_ = l_Array_append___redArg(v___y_294_, v___y_299_);
lean_dec(v___y_299_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v___x_291_, v_value_297_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v___y_302_ = _res.v0;
v___y_303_ = _res.v1;
}
if (v___y_303_ == 0)
{
lean_object* v___y_304_; uint8_t v___y_305_; 
lean_inc(v___y_302_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferType(v___x_291_, v___y_302_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v___y_304_ = _res.v0;
v___y_305_ = _res.v1;
}
if (v___y_305_ == 0)
{
lean_object* v___y_306_; uint8_t v___y_307_; 
lean_inc_ref(v___x_301_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkForallParams(v___x_291_, v___x_301_, v___y_304_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v___y_306_ = _res.v0;
v___y_307_ = _res.v1;
}
lean_dec(v___y_304_);
if (v___y_307_ == 0)
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; uint8_t v_tag_314_; 
v___x_308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_308_, 0, v___y_302_);
v___x_309_ = lean_box(0);
v___x_310_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_310_, 0, v_nameNew_281_);
lean_ctor_set(v___x_310_, 1, v___x_309_);
lean_ctor_set(v___x_310_, 2, v___y_306_);
lean_ctor_set(v___x_310_, 3, v___x_301_);
lean_ctor_set_uint8(v___x_310_, sizeof(void*)*4, v_safe_282_);
v___x_311_ = 0;
v___x_312_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_312_, 0, v___x_310_);
lean_ctor_set(v___x_312_, 1, v___x_308_);
lean_ctor_set(v___x_312_, 2, v_inlineAttr_x3f_283_);
lean_ctor_set_uint8(v___x_312_, sizeof(void*)*3, v___x_311_);
v___x_313_ = l_Lean_Compiler_LCNF_Decl_setLevelParams(v___x_312_);
v_tag_314_ = 0;
struct lean_results_1 _res = {v___x_313_, v_tag_314_};
return _res;
}
else
{
uint8_t v_tag_315_; 
lean_dec(v___y_302_);
lean_dec_ref(v___x_301_);
lean_dec(v_inlineAttr_x3f_283_);
lean_dec(v_nameNew_281_);
v_tag_315_ = 1;
struct lean_results_1 _res = {v___y_306_, v_tag_315_};
return _res;
}
}
else
{
uint8_t v_tag_316_; 
lean_dec(v___y_302_);
lean_dec_ref(v___x_301_);
lean_dec(v_inlineAttr_x3f_283_);
lean_dec(v_nameNew_281_);
v_tag_316_ = 1;
struct lean_results_1 _res = {v___y_304_, v_tag_316_};
return _res;
}
}
else
{
uint8_t v_tag_317_; 
lean_dec_ref(v___x_301_);
lean_dec(v_inlineAttr_x3f_283_);
lean_dec(v_nameNew_281_);
v_tag_317_ = 1;
struct lean_results_1 _res = {v___y_302_, v_tag_317_};
return _res;
}
}
else
{
uint8_t v_tag_318_; 
lean_dec_ref(v_value_297_);
lean_dec(v___y_294_);
lean_dec(v_inlineAttr_x3f_283_);
lean_dec(v_nameNew_281_);
v_tag_318_ = 1;
struct lean_results_1 _res = {v___y_299_, v_tag_318_};
return _res;
}
}
else
{
uint8_t v_tag_319_; 
lean_dec(v_inlineAttr_x3f_283_);
lean_dec(v_nameNew_281_);
lean_dec_ref(v_decl_280_);
v_tag_319_ = 1;
struct lean_results_1 _res = {v___y_294_, v_tag_319_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go___boxed(lean_object* v_closure_320_, lean_object* v_decl_321_, lean_object* v_nameNew_322_, lean_object* v_safe_323_, lean_object* v_inlineAttr_x3f_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
uint8_t v_safe_boxed_332_; uint8_t v_a_boxed_333_; lean_object* v_res_334_; 
v_safe_boxed_332_ = lean_unbox(v_safe_323_);
v_a_boxed_333_ = lean_unbox(v_a_325_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go(v_closure_320_, v_decl_321_, v_nameNew_322_, v_safe_boxed_332_, v_inlineAttr_x3f_324_, v_a_boxed_333_, v_a_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
lean_dec(v_a_330_);
lean_dec_ref(v_a_329_);
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
lean_dec(v_a_326_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_spec__0(lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
if (!lean_is_scalar(v_a_335_))
{
lean_object* v_head_338_; lean_object* v_tail_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_348_; 
v_head_338_ = lean_ctor_get(v_a_335_, 0);
v_tail_339_ = lean_ctor_get(v_a_335_, 1);
v_isSharedCheck_348_ = !lean_is_exclusive(v_a_335_);
if (v_isSharedCheck_348_ == 0)
{
v___x_341_ = v_a_335_;
v_isShared_342_ = v_isSharedCheck_348_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_tail_339_);
lean_inc(v_head_338_);
lean_dec(v_a_335_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_348_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_343_; lean_object* v___x_345_; 
v___x_343_ = l_Lean_mkLevelParam(v_head_338_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 1, v_a_336_);
lean_ctor_set(v___x_341_, 0, v___x_343_);
v___x_345_ = v___x_341_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_343_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_a_336_);
v___x_345_ = v_reuseFailAlloc_347_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
v_a_335_ = v_tail_339_;
v_a_336_ = v___x_345_;
goto _start;
}
}
}
else
{
lean_object* v___x_337_; 
v___x_337_ = l_List_reverse___redArg(v_a_336_);
return v___x_337_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_spec__1(size_t v_sz_349_, size_t v_i_350_, lean_object* v_bs_351_){
_start:
{
uint8_t v___x_352_; 
v___x_352_ = lean_usize_dec_lt(v_i_350_, v_sz_349_);
if (v___x_352_ == 0)
{
return v_bs_351_;
}
else
{
lean_object* v_v_353_; lean_object* v_fvarId_354_; lean_object* v___x_355_; lean_object* v_bs_x27_356_; lean_object* v___x_357_; size_t v___x_358_; size_t v___x_359_; lean_object* v___x_360_; 
v_v_353_ = lean_array_uget_borrowed(v_bs_351_, v_i_350_);
v_fvarId_354_ = lean_ctor_get(v_v_353_, 0);
lean_inc(v_fvarId_354_);
v___x_355_ = lean_unsigned_to_nat(0u);
v_bs_x27_356_ = lean_array_uset(v_bs_351_, v_i_350_, v___x_355_);
v___x_357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_357_, 0, v_fvarId_354_);
v___x_358_ = ((size_t)1ULL);
v___x_359_ = lean_usize_add(v_i_350_, v___x_358_);
v___x_360_ = lean_array_uset(v_bs_x27_356_, v_i_350_, v___x_357_);
v_i_350_ = v___x_359_;
v_bs_351_ = v___x_360_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_spec__1___boxed(lean_object* v_sz_362_, lean_object* v_i_363_, lean_object* v_bs_364_){
_start:
{
size_t v_sz_boxed_365_; size_t v_i_boxed_366_; lean_object* v_res_367_; 
v_sz_boxed_365_ = lean_unbox_usize(v_sz_362_);
lean_dec(v_sz_362_);
v_i_boxed_366_ = lean_unbox_usize(v_i_363_);
lean_dec(v_i_363_);
v_res_367_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_spec__1(v_sz_boxed_365_, v_i_boxed_366_, v_bs_364_);
return v_res_367_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_368_ = lean_box(0);
v___x_369_ = lean_unsigned_to_nat(16u);
v___x_370_ = lean_mk_array(v___x_369_, v___x_368_);
return v___x_370_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_371_ = lean_obj_once(&l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__0, &l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__0);
v___x_372_ = lean_unsigned_to_nat(0u);
v___x_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
lean_ctor_set(v___x_373_, 1, v___x_371_);
return v___x_373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg(lean_object* v_closure_374_, lean_object* v_decl_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v___y_384_; lean_object* v_auxDeclName_385_; lean_object* v___y_386_; lean_object* v___y_393_; uint8_t v___y_394_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDeclName___redArg(v_a_376_, v_a_377_, v_a_378_, v_a_380_, v_a_381_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
if (v___y_394_ == 0)
{
lean_object* v_inlineAttr_x3f_396_; lean_object* v_toSignature_397_; lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; uint8_t v_inheritInlineAttrs_440_; 
v_inheritInlineAttrs_440_ = lean_ctor_get_uint8(v_a_376_, sizeof(void*)*3 + 1);
if (v_inheritInlineAttrs_440_ == 0)
{
lean_object* v_mainDecl_441_; lean_object* v_toSignature_442_; lean_object* v___x_443_; 
v_mainDecl_441_ = lean_ctor_get(v_a_376_, 1);
v_toSignature_442_ = lean_ctor_get(v_mainDecl_441_, 0);
v___x_443_ = lean_box(0);
v_inlineAttr_x3f_396_ = v___x_443_;
v_toSignature_397_ = v_toSignature_442_;
v___y_398_ = v_a_377_;
v___y_399_ = v_a_378_;
v___y_400_ = v_a_379_;
v___y_401_ = v_a_380_;
v___y_402_ = v_a_381_;
goto v___jp_395_;
}
else
{
lean_object* v_mainDecl_444_; lean_object* v_toSignature_445_; lean_object* v_inlineAttr_x3f_446_; 
v_mainDecl_444_ = lean_ctor_get(v_a_376_, 1);
v_toSignature_445_ = lean_ctor_get(v_mainDecl_444_, 0);
v_inlineAttr_x3f_446_ = lean_ctor_get(v_mainDecl_444_, 2);
v_inlineAttr_x3f_396_ = v_inlineAttr_x3f_446_;
v_toSignature_397_ = v_toSignature_445_;
v___y_398_ = v_a_377_;
v___y_399_ = v_a_378_;
v___y_400_ = v_a_379_;
v___y_401_ = v_a_380_;
v___y_402_ = v_a_381_;
goto v___jp_395_;
}
v___jp_395_:
{
uint8_t v_safe_403_; uint8_t v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; lean_object* v___x_408_; lean_object* v___y_409_; uint8_t v___y_410_; 
v_safe_403_ = lean_ctor_get_uint8(v_toSignature_397_, sizeof(void*)*4);
v___x_404_ = 0;
v___x_405_ = lean_unsigned_to_nat(0u);
v___x_406_ = lean_obj_once(&l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__1, &l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___closed__1);
v___x_407_ = 0;
v___x_408_ = lean_st_mk_ref(v___x_406_);
lean_inc(v_inlineAttr_x3f_396_);
lean_inc_ref(v_decl_375_);
lean_inc_ref(v_closure_374_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_go(v_closure_374_, v_decl_375_, v___y_393_, v_safe_403_, v_inlineAttr_x3f_396_, v___x_407_, v___x_408_, v___y_399_, v___y_400_, v___y_401_, v___y_402_);
v___y_409_ = _res.v0;
v___y_410_ = _res.v1;
}
if (v___y_410_ == 0)
{
lean_object* v___x_411_; lean_object* v_toSignature_412_; lean_object* v_name_413_; lean_object* v_levelParams_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___y_417_; uint8_t v___y_418_; 
v___x_411_ = lean_st_ref_get(v___x_408_);
lean_dec(v___x_408_);
lean_dec(v___x_411_);
v_toSignature_412_ = lean_ctor_get(v___y_409_, 0);
v_name_413_ = lean_ctor_get(v_toSignature_412_, 0);
v_levelParams_414_ = lean_ctor_get(v_toSignature_412_, 1);
v___x_415_ = lean_box(0);
lean_inc(v_levelParams_414_);
v___x_416_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_spec__0(v_levelParams_414_, v___x_415_);
lean_inc(v___y_409_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_cacheAuxDecl___redArg(v___x_404_, v___y_409_, v___y_401_, v___y_402_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
if (v___y_418_ == 0)
{
if (!lean_is_scalar(v___y_417_))
{
lean_object* v_declName_434_; lean_object* v___y_435_; uint8_t v___y_436_; 
v_declName_434_ = lean_ctor_get(v___y_417_, 0);
lean_inc(v_declName_434_);
lean_dec_ref_known(v___y_417_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseDecl(v___x_404_, v___y_409_, v___y_399_, v___y_400_, v___y_401_, v___y_402_);
v___y_435_ = _res.v0;
v___y_436_ = _res.v1;
}
if (v___y_436_ == 0)
{
lean_dec(v___y_435_);
v___y_384_ = v___x_416_;
v_auxDeclName_385_ = v_declName_434_;
v___y_386_ = v___y_400_;
goto v___jp_383_;
}
else
{
uint8_t v_tag_437_; 
lean_dec(v_declName_434_);
lean_dec(v___x_416_);
lean_dec_ref(v_decl_375_);
lean_dec_ref(v_closure_374_);
v_tag_437_ = 1;
struct lean_results_1 _res = {v___y_435_, v_tag_437_};
return _res;
}
}
else
{
lean_object* v___y_419_; uint8_t v___y_420_; 
lean_inc(v_name_413_);
lean_inc(v___y_409_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_save(v___x_404_, v___y_409_, v___y_399_, v___y_400_, v___y_401_, v___y_402_);
v___y_419_ = _res.v0;
v___y_420_ = _res.v1;
}
if (v___y_420_ == 0)
{
lean_object* v___x_421_; lean_object* v_decls_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_431_; 
lean_dec(v___y_419_);
v___x_421_ = lean_st_ref_take(v___y_398_);
v_decls_422_ = lean_ctor_get(v___x_421_, 0);
v_isSharedCheck_431_ = !lean_is_exclusive(v___x_421_);
if (v_isSharedCheck_431_ == 0)
{
lean_object* v_unused_432_; 
v_unused_432_ = lean_ctor_get(v___x_421_, 1);
lean_dec(v_unused_432_);
v___x_424_ = v___x_421_;
v_isShared_425_ = v_isSharedCheck_431_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_decls_422_);
lean_dec(v___x_421_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_431_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v___x_426_; lean_object* v___x_428_; 
v___x_426_ = lean_array_push(v_decls_422_, v___y_409_);
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 1, v___x_405_);
lean_ctor_set(v___x_424_, 0, v___x_426_);
v___x_428_ = v___x_424_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v___x_426_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v___x_405_);
v___x_428_ = v_reuseFailAlloc_430_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
lean_object* v___x_429_; 
v___x_429_ = lean_st_ref_put(v___y_398_, v___x_428_);
v___y_384_ = v___x_416_;
v_auxDeclName_385_ = v_name_413_;
v___y_386_ = v___y_400_;
goto v___jp_383_;
}
}
}
else
{
uint8_t v_tag_433_; 
lean_dec(v___x_416_);
lean_dec(v_name_413_);
lean_dec(v___y_409_);
lean_dec_ref(v_decl_375_);
lean_dec_ref(v_closure_374_);
v_tag_433_ = 1;
struct lean_results_1 _res = {v___y_419_, v_tag_433_};
return _res;
}
}
}
else
{
uint8_t v_tag_438_; 
lean_dec(v___x_416_);
lean_dec(v___y_409_);
lean_dec_ref(v_decl_375_);
lean_dec_ref(v_closure_374_);
v_tag_438_ = 1;
struct lean_results_1 _res = {v___y_417_, v_tag_438_};
return _res;
}
}
else
{
uint8_t v_tag_439_; 
lean_dec(v___x_408_);
lean_dec_ref(v_decl_375_);
lean_dec_ref(v_closure_374_);
v_tag_439_ = 1;
struct lean_results_1 _res = {v___y_409_, v_tag_439_};
return _res;
}
}
}
else
{
uint8_t v_tag_447_; 
lean_dec_ref(v_decl_375_);
lean_dec_ref(v_closure_374_);
v_tag_447_ = 1;
struct lean_results_1 _res = {v___y_393_, v_tag_447_};
return _res;
}
v___jp_383_:
{
size_t v_sz_387_; size_t v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___y_391_; uint8_t v___y_392_; 
v_sz_387_ = lean_array_size(v_closure_374_);
v___x_388_ = ((size_t)0ULL);
v___x_389_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl_spec__1(v_sz_387_, v___x_388_, v_closure_374_);
v___x_390_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_390_, 0, v_auxDeclName_385_);
lean_ctor_set(v___x_390_, 1, v___y_384_);
lean_ctor_set(v___x_390_, 2, v___x_389_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___redArg(v_decl_375_, v___x_390_, v___y_386_);
v___y_391_ = _res.v0;
v___y_392_ = _res.v1;
}
lean_dec_ref(v_decl_375_);
struct lean_results_1 _res = {v___y_391_, v___y_392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg___boxed(lean_object* v_closure_448_, lean_object* v_decl_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_){
_start:
{
lean_object* v_res_457_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg(v_closure_448_, v_decl_449_, v_a_450_, v_a_451_, v_a_452_, v_a_453_, v_a_454_, v_a_455_);
v_res_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_457_, 0, _res.v0);
}
lean_dec(v_a_455_);
lean_dec_ref(v_a_454_);
lean_dec(v_a_453_);
lean_dec_ref(v_a_452_);
lean_dec(v_a_451_);
lean_dec_ref(v_a_450_);
return v_res_457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl(lean_object* v_closure_458_, lean_object* v_decl_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_){
_start:
{
return l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg(v_closure_458_, v_decl_459_, v_a_460_, v_a_461_, v_a_463_, v_a_464_, v_a_465_, v_a_466_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___boxed(lean_object* v_closure_470_, lean_object* v_decl_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl(v_closure_470_, v_decl_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
lean_dec(v_a_476_);
lean_dec_ref(v_a_475_);
lean_dec(v_a_474_);
lean_dec(v_a_473_);
lean_dec_ref(v_a_472_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg(lean_object* v_as_483_, size_t v_sz_484_, size_t v_i_485_, lean_object* v_b_486_){
_start:
{
uint8_t v___x_488_; 
v___x_488_ = lean_usize_dec_lt(v_i_485_, v_sz_484_);
if (v___x_488_ == 0)
{
uint8_t v_tag_489_; 
v_tag_489_ = 0;
struct lean_results_1 _res = {v_b_486_, v_tag_489_};
return _res;
}
else
{
lean_object* v_snd_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_537_; 
v_snd_490_ = lean_ctor_get(v_b_486_, 1);
v_isSharedCheck_537_ = !lean_is_exclusive(v_b_486_);
if (v_isSharedCheck_537_ == 0)
{
lean_object* v_unused_538_; 
v_unused_538_ = lean_ctor_get(v_b_486_, 0);
lean_dec(v_unused_538_);
v___x_492_ = v_b_486_;
v_isShared_493_ = v_isSharedCheck_537_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_snd_490_);
lean_dec(v_b_486_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_537_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v_array_494_; lean_object* v_start_495_; lean_object* v_stop_496_; lean_object* v___x_497_; uint8_t v___x_498_; 
v_array_494_ = lean_ctor_get(v_snd_490_, 0);
v_start_495_ = lean_ctor_get(v_snd_490_, 1);
v_stop_496_ = lean_ctor_get(v_snd_490_, 2);
v___x_497_ = lean_box(0);
v___x_498_ = lean_nat_dec_lt(v_start_495_, v_stop_496_);
if (v___x_498_ == 0)
{
lean_object* v___x_500_; 
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 0, v___x_497_);
v___x_500_ = v___x_492_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_502_, 1, v_snd_490_);
v___x_500_ = v_reuseFailAlloc_502_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
uint8_t v_tag_501_; 
v_tag_501_ = 0;
struct lean_results_1 _res = {v___x_500_, v_tag_501_};
return _res;
}
}
else
{
lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_533_; 
lean_inc(v_stop_496_);
lean_inc(v_start_495_);
lean_inc_ref(v_array_494_);
v_isSharedCheck_533_ = !lean_is_exclusive(v_snd_490_);
if (v_isSharedCheck_533_ == 0)
{
lean_object* v_unused_534_; lean_object* v_unused_535_; lean_object* v_unused_536_; 
v_unused_534_ = lean_ctor_get(v_snd_490_, 2);
lean_dec(v_unused_534_);
v_unused_535_ = lean_ctor_get(v_snd_490_, 1);
lean_dec(v_unused_535_);
v_unused_536_ = lean_ctor_get(v_snd_490_, 0);
lean_dec(v_unused_536_);
v___x_504_ = v_snd_490_;
v_isShared_505_ = v_isSharedCheck_533_;
goto v_resetjp_503_;
}
else
{
lean_dec(v_snd_490_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_533_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
lean_object* v_a_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_511_; 
v_a_506_ = lean_array_uget_borrowed(v_as_483_, v_i_485_);
v___x_507_ = lean_array_fget(v_array_494_, v_start_495_);
v___x_508_ = lean_unsigned_to_nat(1u);
v___x_509_ = lean_nat_add(v_start_495_, v___x_508_);
lean_dec(v_start_495_);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 1, v___x_509_);
v___x_511_ = v___x_504_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v_array_494_);
lean_ctor_set(v_reuseFailAlloc_532_, 1, v___x_509_);
lean_ctor_set(v_reuseFailAlloc_532_, 2, v_stop_496_);
v___x_511_ = v_reuseFailAlloc_532_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
if (lean_obj_tag(v_a_506_) == 1)
{
lean_object* v_fvarId_512_; lean_object* v_fvarId_513_; uint8_t v___x_514_; 
v_fvarId_512_ = lean_ctor_get(v_a_506_, 0);
v_fvarId_513_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_fvarId_513_);
lean_dec(v___x_507_);
v___x_514_ = l_Lean_instBEqFVarId_beq(v_fvarId_512_, v_fvarId_513_);
lean_dec(v_fvarId_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_517_; 
v___x_515_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg___closed__0));
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_511_);
lean_ctor_set(v___x_492_, 0, v___x_515_);
v___x_517_ = v___x_492_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v___x_511_);
v___x_517_ = v_reuseFailAlloc_519_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
uint8_t v_tag_518_; 
v_tag_518_ = 0;
struct lean_results_1 _res = {v___x_517_, v_tag_518_};
return _res;
}
}
else
{
lean_object* v___x_521_; 
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_511_);
lean_ctor_set(v___x_492_, 0, v___x_497_);
v___x_521_ = v___x_492_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v___x_511_);
v___x_521_ = v_reuseFailAlloc_526_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
size_t v___x_522_; size_t v___x_523_; 
v___x_522_ = ((size_t)1ULL);
v___x_523_ = lean_usize_add(v_i_485_, v___x_522_);
v_i_485_ = v___x_523_;
v_b_486_ = v___x_521_;
goto _start;
}
}
}
else
{
lean_object* v___x_527_; lean_object* v___x_529_; 
lean_dec(v___x_507_);
v___x_527_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg___closed__0));
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_511_);
lean_ctor_set(v___x_492_, 0, v___x_527_);
v___x_529_ = v___x_492_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_531_, 1, v___x_511_);
v___x_529_ = v_reuseFailAlloc_531_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
uint8_t v_tag_530_; 
v_tag_530_ = 0;
struct lean_results_1 _res = {v___x_529_, v_tag_530_};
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg___boxed(lean_object* v_as_539_, lean_object* v_sz_540_, lean_object* v_i_541_, lean_object* v_b_542_, lean_object* v___y_543_){
_start:
{
size_t v_sz_boxed_544_; size_t v_i_boxed_545_; lean_object* v_res_546_; 
v_sz_boxed_544_ = lean_unbox_usize(v_sz_540_);
lean_dec(v_sz_540_);
v_i_boxed_545_ = lean_unbox_usize(v_i_541_);
lean_dec(v_i_541_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg(v_as_539_, v_sz_boxed_544_, v_i_boxed_545_, v_b_542_);
v_res_546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_546_, 0, _res.v0);
}
lean_dec_ref(v_as_539_);
return v_res_546_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f(lean_object* v_decl_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_){
_start:
{
uint8_t v_allowEtaContraction_561_; 
v_allowEtaContraction_561_ = lean_ctor_get_uint8(v_a_550_, sizeof(void*)*3 + 2);
if (v_allowEtaContraction_561_ == 0)
{
lean_object* v___x_562_; uint8_t v_tag_563_; 
lean_dec_ref(v_decl_549_);
v___x_562_ = lean_box(0);
v_tag_563_ = 0;
struct lean_results_1 _res = {v___x_562_, v_tag_563_};
return _res;
}
else
{
lean_object* v_value_564_; 
v_value_564_ = lean_ctor_get(v_decl_549_, 4);
lean_inc_ref(v_value_564_);
if (lean_ptr_tag(v_value_564_) == 0)
{
lean_object* v_decl_565_; lean_object* v_value_566_; 
v_decl_565_ = lean_ctor_get(v_value_564_, 0);
lean_inc_ref(v_decl_565_);
v_value_566_ = lean_ctor_get(v_decl_565_, 3);
lean_inc(v_value_566_);
if (lean_obj_tag(v_value_566_) == 3)
{
lean_object* v_k_567_; lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_628_; 
v_k_567_ = lean_ctor_get(v_value_564_, 1);
v_isSharedCheck_628_ = !lean_is_exclusive(v_value_564_);
if (v_isSharedCheck_628_ == 0)
{
lean_object* v_unused_629_; 
v_unused_629_ = lean_ctor_get(v_value_564_, 0);
lean_dec(v_unused_629_);
v___x_569_ = v_value_564_;
v_isShared_570_ = v_isSharedCheck_628_;
goto v_resetjp_568_;
}
else
{
lean_inc(v_k_567_);
lean_dec(v_value_564_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_628_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
if (lean_ptr_tag(v_k_567_) == 5)
{
lean_object* v_params_571_; lean_object* v_fvarId_572_; lean_object* v_declName_573_; lean_object* v_us_574_; lean_object* v_args_575_; lean_object* v___x_577_; uint8_t v_isShared_578_; uint8_t v_isSharedCheck_627_; 
v_params_571_ = lean_ctor_get(v_decl_549_, 2);
v_fvarId_572_ = lean_ctor_get(v_decl_565_, 0);
lean_inc(v_fvarId_572_);
lean_dec_ref(v_decl_565_);
v_declName_573_ = lean_ctor_get(v_value_566_, 0);
v_us_574_ = lean_ctor_get(v_value_566_, 1);
v_args_575_ = lean_ctor_get(v_value_566_, 2);
v_isSharedCheck_627_ = !lean_is_exclusive(v_value_566_);
if (v_isSharedCheck_627_ == 0)
{
v___x_577_ = v_value_566_;
v_isShared_578_ = v_isSharedCheck_627_;
goto v_resetjp_576_;
}
else
{
lean_inc(v_args_575_);
lean_inc(v_us_574_);
lean_inc(v_declName_573_);
lean_dec(v_value_566_);
v___x_577_ = lean_box(0);
v_isShared_578_ = v_isSharedCheck_627_;
goto v_resetjp_576_;
}
v_resetjp_576_:
{
lean_object* v_fvarId_579_; uint8_t v___x_580_; 
v_fvarId_579_ = lean_ctor_get(v_k_567_, 0);
lean_inc(v_fvarId_579_);
lean_dec_ref_known(v_k_567_, 1);
v___x_580_ = l_Lean_instBEqFVarId_beq(v_fvarId_572_, v_fvarId_579_);
lean_dec(v_fvarId_579_);
lean_dec(v_fvarId_572_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; uint8_t v_tag_582_; 
lean_del_object(v___x_577_);
lean_dec_ref(v_args_575_);
lean_dec(v_us_574_);
lean_dec(v_declName_573_);
lean_del_object(v___x_569_);
lean_dec_ref(v_decl_549_);
v___x_581_ = lean_box(0);
v_tag_582_ = 0;
struct lean_results_1 _res = {v___x_581_, v_tag_582_};
return _res;
}
else
{
lean_object* v___x_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_583_ = lean_array_get_size(v_args_575_);
v___x_584_ = lean_array_get_size(v_params_571_);
v___x_585_ = lean_nat_dec_eq(v___x_583_, v___x_584_);
if (v___x_585_ == 0)
{
lean_object* v___x_586_; uint8_t v_tag_587_; 
lean_del_object(v___x_577_);
lean_dec_ref(v_args_575_);
lean_dec(v_us_574_);
lean_dec(v_declName_573_);
lean_del_object(v___x_569_);
lean_dec_ref(v_decl_549_);
v___x_586_ = lean_box(0);
v_tag_587_ = 0;
struct lean_results_1 _res = {v___x_586_, v_tag_587_};
return _res;
}
else
{
lean_object* v___y_588_; uint8_t v___y_589_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_553_);
v___y_588_ = _res.v0;
v___y_589_ = _res.v1;
}
if (v___y_589_ == 0)
{
uint8_t v___x_590_; lean_object* v___y_591_; uint8_t v___y_592_; 
v___x_590_ = lean_unbox(v___y_588_);
lean_dec(v___y_588_);
lean_inc(v_declName_573_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_573_, v___x_590_, v_a_555_, v_a_556_);
v___y_591_ = _res.v0;
v___y_592_ = _res.v1;
}
if (v___y_592_ == 0)
{
if (lean_obj_tag(v___y_591_) == 1)
{
lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_621_; 
v_isSharedCheck_621_ = !lean_is_exclusive(v___y_591_);
if (v_isSharedCheck_621_ == 0)
{
lean_object* v_unused_622_; 
v_unused_622_ = lean_ctor_get(v___y_591_, 0);
lean_dec(v_unused_622_);
v___x_594_ = v___y_591_;
v_isShared_595_ = v_isSharedCheck_621_;
goto v_resetjp_593_;
}
else
{
lean_dec(v___y_591_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_621_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_600_; 
v___x_596_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_params_571_);
v___x_597_ = l_Array_toSubarray___redArg(v_params_571_, v___x_596_, v___x_584_);
v___x_598_ = lean_box(0);
if (v_isShared_570_ == 0)
{
lean_ctor_set(v___x_569_, 1, v___x_597_);
lean_ctor_set(v___x_569_, 0, v___x_598_);
v___x_600_ = v___x_569_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v___x_598_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v___x_597_);
v___x_600_ = v_reuseFailAlloc_620_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
size_t v_sz_601_; size_t v___x_602_; lean_object* v___y_603_; uint8_t v___y_604_; 
v_sz_601_ = lean_array_size(v_args_575_);
v___x_602_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg(v_args_575_, v_sz_601_, v___x_602_, v___x_600_);
v___y_603_ = _res.v0;
v___y_604_ = _res.v1;
}
lean_dec_ref(v_args_575_);
if (v___y_604_ == 0)
{
lean_object* v_fst_605_; 
v_fst_605_ = lean_ctor_get(v___y_603_, 0);
lean_inc(v_fst_605_);
lean_dec(v___y_603_);
if (!lean_is_scalar(v_fst_605_))
{
lean_object* v_val_617_; uint8_t v_tag_618_; 
lean_del_object(v___x_594_);
lean_del_object(v___x_577_);
lean_dec(v_us_574_);
lean_dec(v_declName_573_);
lean_dec_ref(v_decl_549_);
v_val_617_ = lean_ctor_get(v_fst_605_, 0);
lean_inc(v_val_617_);
lean_dec_ref_known(v_fst_605_, 1);
v_tag_618_ = 0;
struct lean_results_1 _res = {v_val_617_, v_tag_618_};
return _res;
}
else
{
lean_object* v___x_606_; lean_object* v___x_608_; 
v___x_606_ = ((lean_object*)(l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f___closed__0));
if (v_isShared_578_ == 0)
{
lean_ctor_set(v___x_577_, 2, v___x_606_);
v___x_608_ = v___x_577_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v_declName_573_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_us_574_);
lean_ctor_set(v_reuseFailAlloc_616_, 2, v___x_606_);
v___x_608_ = v_reuseFailAlloc_616_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
lean_object* v___y_609_; uint8_t v___y_610_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_replaceFunDecl___redArg(v_decl_549_, v___x_608_, v_a_554_);
v___y_609_ = _res.v0;
v___y_610_ = _res.v1;
}
lean_dec_ref(v_decl_549_);
if (v___y_610_ == 0)
{
lean_object* v___x_612_; 
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 0, v___y_609_);
v___x_612_ = v___x_594_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___y_609_);
v___x_612_ = v_reuseFailAlloc_614_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
uint8_t v_tag_613_; 
v_tag_613_ = 0;
struct lean_results_1 _res = {v___x_612_, v_tag_613_};
return _res;
}
}
else
{
uint8_t v_tag_615_; 
lean_del_object(v___x_594_);
v_tag_615_ = 1;
struct lean_results_1 _res = {v___y_609_, v_tag_615_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_619_; 
lean_del_object(v___x_594_);
lean_del_object(v___x_577_);
lean_dec(v_us_574_);
lean_dec(v_declName_573_);
lean_dec_ref(v_decl_549_);
v_tag_619_ = 1;
struct lean_results_1 _res = {v___y_603_, v_tag_619_};
return _res;
}
}
}
}
else
{
lean_object* v___x_623_; uint8_t v_tag_624_; 
lean_dec(v___y_591_);
lean_del_object(v___x_577_);
lean_dec_ref(v_args_575_);
lean_dec(v_us_574_);
lean_dec(v_declName_573_);
lean_del_object(v___x_569_);
lean_dec_ref(v_decl_549_);
v___x_623_ = lean_box(0);
v_tag_624_ = 0;
struct lean_results_1 _res = {v___x_623_, v_tag_624_};
return _res;
}
}
else
{
uint8_t v_tag_625_; 
lean_del_object(v___x_577_);
lean_dec_ref(v_args_575_);
lean_dec(v_us_574_);
lean_dec(v_declName_573_);
lean_del_object(v___x_569_);
lean_dec_ref(v_decl_549_);
v_tag_625_ = 1;
struct lean_results_1 _res = {v___y_591_, v_tag_625_};
return _res;
}
}
else
{
uint8_t v_tag_626_; 
lean_del_object(v___x_577_);
lean_dec_ref(v_args_575_);
lean_dec(v_us_574_);
lean_dec(v_declName_573_);
lean_del_object(v___x_569_);
lean_dec_ref(v_decl_549_);
v_tag_626_ = 1;
struct lean_results_1 _res = {v___y_588_, v_tag_626_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_569_);
lean_dec_ref_known(v_value_566_, 3);
lean_dec_ref(v_k_567_);
lean_dec_ref(v_decl_565_);
lean_dec_ref(v_decl_549_);
goto v___jp_558_;
}
}
}
else
{
lean_dec(v_value_566_);
lean_dec_ref(v_decl_565_);
lean_dec_ref_known(v_value_564_, 2);
lean_dec_ref(v_decl_549_);
goto v___jp_558_;
}
}
else
{
lean_dec_ref(v_value_564_);
lean_dec_ref(v_decl_549_);
goto v___jp_558_;
}
}
v___jp_558_:
{
lean_object* v___x_559_; uint8_t v_tag_560_; 
v___x_559_ = lean_box(0);
v_tag_560_ = 0;
struct lean_results_1 _res = {v___x_559_, v_tag_560_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f___boxed(lean_object* v_decl_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_){
_start:
{
lean_object* v_res_639_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f(v_decl_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_);
v_res_639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_639_, 0, _res.v0);
}
lean_dec(v_a_637_);
lean_dec_ref(v_a_636_);
lean_dec(v_a_635_);
lean_dec_ref(v_a_634_);
lean_dec(v_a_633_);
lean_dec(v_a_632_);
lean_dec_ref(v_a_631_);
return v_res_639_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0(lean_object* v_as_640_, size_t v_sz_641_, size_t v_i_642_, lean_object* v_b_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___redArg(v_as_640_, v_sz_641_, v_i_642_, v_b_643_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0___boxed(lean_object* v_as_654_, lean_object* v_sz_655_, lean_object* v_i_656_, lean_object* v_b_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
size_t v_sz_boxed_666_; size_t v_i_boxed_667_; lean_object* v_res_668_; 
v_sz_boxed_666_ = lean_unbox_usize(v_sz_655_);
lean_dec(v_sz_655_);
v_i_boxed_667_ = lean_unbox_usize(v_i_656_);
lean_dec(v_i_656_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f_spec__0(v_as_654_, v_sz_boxed_666_, v_i_boxed_667_, v_b_657_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_);
v_res_668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_668_, 0, _res.v0);
}
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
lean_dec(v___y_660_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec_ref(v_as_654_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LambdaLifting_visitFunDecl_spec__0(lean_object* v_as_669_, size_t v_i_670_, size_t v_stop_671_, lean_object* v_b_672_){
_start:
{
uint8_t v___x_673_; 
v___x_673_ = lean_usize_dec_eq(v_i_670_, v_stop_671_);
if (v___x_673_ == 0)
{
lean_object* v___x_674_; lean_object* v_fvarId_675_; lean_object* v___x_676_; size_t v___x_677_; size_t v___x_678_; 
v___x_674_ = lean_array_uget_borrowed(v_as_669_, v_i_670_);
v_fvarId_675_ = lean_ctor_get(v___x_674_, 0);
lean_inc(v_fvarId_675_);
v___x_676_ = l_Lean_FVarIdSet_insert(v_b_672_, v_fvarId_675_);
v___x_677_ = ((size_t)1ULL);
v___x_678_ = lean_usize_add(v_i_670_, v___x_677_);
v_i_670_ = v___x_678_;
v_b_672_ = v___x_676_;
goto _start;
}
else
{
return v_b_672_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LambdaLifting_visitFunDecl_spec__0___boxed(lean_object* v_as_680_, lean_object* v_i_681_, lean_object* v_stop_682_, lean_object* v_b_683_){
_start:
{
size_t v_i_boxed_684_; size_t v_stop_boxed_685_; lean_object* v_res_686_; 
v_i_boxed_684_ = lean_unbox_usize(v_i_681_);
lean_dec(v_i_681_);
v_stop_boxed_685_ = lean_unbox_usize(v_stop_682_);
lean_dec(v_stop_682_);
v_res_686_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LambdaLifting_visitFunDecl_spec__0(v_as_680_, v_i_boxed_684_, v_stop_boxed_685_, v_b_683_);
lean_dec_ref(v_as_680_);
return v_res_686_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2___redArg(lean_object* v_k_687_, lean_object* v_t_688_){
_start:
{
if (!lean_is_scalar(v_t_688_))
{
lean_object* v_k_689_; lean_object* v_l_690_; lean_object* v_r_691_; uint8_t v___x_692_; 
v_k_689_ = lean_ctor_get(v_t_688_, 1);
v_l_690_ = lean_ctor_get(v_t_688_, 3);
v_r_691_ = lean_ctor_get(v_t_688_, 4);
v___x_692_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_687_, v_k_689_);
switch(v___x_692_)
{
case 0:
{
v_t_688_ = v_l_690_;
goto _start;
}
case 1:
{
uint8_t v___x_694_; 
v___x_694_ = 1;
return v___x_694_;
}
case 2:
{
v_t_688_ = v_r_691_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_696_; 
v___x_696_ = 0;
return v___x_696_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2___redArg___boxed(lean_object* v_k_697_, lean_object* v_t_698_){
_start:
{
uint8_t v_res_699_; lean_object* v_r_700_; 
v_res_699_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2___redArg(v_k_697_, v_t_698_);
lean_dec(v_t_698_);
lean_dec(v_k_697_);
v_r_700_ = lean_box(v_res_699_);
return v_r_700_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__0(lean_object* v_a_701_, lean_object* v___y_702_){
_start:
{
uint8_t v___x_703_; 
v___x_703_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2___redArg(v___y_702_, v_a_701_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__0___boxed(lean_object* v_a_704_, lean_object* v___y_705_){
_start:
{
uint8_t v_res_706_; lean_object* v_r_707_; 
v_res_706_ = l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__0(v_a_704_, v___y_705_);
lean_dec(v___y_705_);
lean_dec(v_a_704_);
v_r_707_ = lean_box(v_res_706_);
return v_r_707_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__1(uint8_t v_a_708_, lean_object* v_x_709_){
_start:
{
return v_a_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__1___boxed(lean_object* v_a_710_, lean_object* v_x_711_){
_start:
{
uint8_t v_a_10890__boxed_712_; uint8_t v_res_713_; lean_object* v_r_714_; 
v_a_10890__boxed_712_ = lean_unbox(v_a_710_);
v_res_713_ = l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__1(v_a_10890__boxed_712_, v_x_711_);
lean_dec(v_x_711_);
v_r_714_ = lean_box(v_res_713_);
return v_r_714_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__3(lean_object* v_i_715_, lean_object* v_as_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v___x_725_; uint8_t v___x_726_; 
v___x_725_ = lean_array_get_size(v_as_716_);
v___x_726_ = lean_nat_dec_lt(v_i_715_, v___x_725_);
if (v___x_726_ == 0)
{
uint8_t v_tag_727_; 
lean_dec(v_i_715_);
v_tag_727_ = 0;
struct lean_results_1 _res = {v_as_716_, v_tag_727_};
return _res;
}
else
{
lean_object* v_a_728_; lean_object* v_a_730_; 
v_a_728_ = lean_array_fget_borrowed(v_as_716_, v_i_715_);
if (lean_obj_tag(v_a_728_) == 0)
{
lean_object* v_params_743_; lean_object* v_code_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v_params_743_ = lean_ctor_get(v_a_728_, 1);
v_code_744_ = lean_ctor_get(v_a_728_, 2);
v___x_745_ = lean_unsigned_to_nat(0u);
v___x_746_ = lean_array_get_size(v_params_743_);
v___x_747_ = lean_nat_dec_lt(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___y_748_; uint8_t v___y_749_; 
lean_inc_ref(v_code_744_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_code_744_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_);
v___y_748_ = _res.v0;
v___y_749_ = _res.v1;
}
if (v___y_749_ == 0)
{
lean_object* v___x_750_; 
lean_inc_ref(v_a_728_);
v___x_750_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_728_, v___y_748_);
v_a_730_ = v___x_750_;
goto v___jp_729_;
}
else
{
uint8_t v_tag_751_; 
lean_dec_ref(v_as_716_);
lean_dec(v_i_715_);
v_tag_751_ = 1;
struct lean_results_1 _res = {v___y_748_, v_tag_751_};
return _res;
}
}
else
{
size_t v___x_752_; size_t v___x_753_; lean_object* v___x_754_; lean_object* v___y_755_; uint8_t v___y_756_; 
v___x_752_ = ((size_t)0ULL);
v___x_753_ = lean_usize_of_nat(v___x_746_);
lean_inc(v___y_719_);
v___x_754_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LambdaLifting_visitFunDecl_spec__0(v_params_743_, v___x_752_, v___x_753_, v___y_719_);
lean_inc_ref(v_code_744_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_code_744_, v___y_717_, v___y_718_, v___x_754_, v___y_720_, v___y_721_, v___y_722_, v___y_723_);
v___y_755_ = _res.v0;
v___y_756_ = _res.v1;
}
lean_dec(v___x_754_);
if (v___y_756_ == 0)
{
lean_object* v___x_757_; 
lean_inc_ref(v_a_728_);
v___x_757_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_728_, v___y_755_);
v_a_730_ = v___x_757_;
goto v___jp_729_;
}
else
{
uint8_t v_tag_758_; 
lean_dec_ref(v_as_716_);
lean_dec(v_i_715_);
v_tag_758_ = 1;
struct lean_results_1 _res = {v___y_755_, v_tag_758_};
return _res;
}
}
}
else
{
lean_object* v_code_759_; lean_object* v___y_760_; uint8_t v___y_761_; 
v_code_759_ = lean_ctor_get(v_a_728_, 0);
lean_inc_ref(v_code_759_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_code_759_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_);
v___y_760_ = _res.v0;
v___y_761_ = _res.v1;
}
if (v___y_761_ == 0)
{
lean_object* v___x_762_; 
lean_inc_ref(v_a_728_);
v___x_762_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_728_, v___y_760_);
v_a_730_ = v___x_762_;
goto v___jp_729_;
}
else
{
uint8_t v_tag_763_; 
lean_dec_ref(v_as_716_);
lean_dec(v_i_715_);
v_tag_763_ = 1;
struct lean_results_1 _res = {v___y_760_, v_tag_763_};
return _res;
}
}
v___jp_729_:
{
size_t v___x_731_; size_t v___x_732_; uint8_t v___x_733_; 
v___x_731_ = lean_ptr_addr(v_a_728_);
v___x_732_ = lean_ptr_addr(v_a_730_);
v___x_733_ = lean_usize_dec_eq(v___x_731_, v___x_732_);
if (v___x_733_ == 0)
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_734_ = lean_unsigned_to_nat(1u);
v___x_735_ = lean_nat_add(v_i_715_, v___x_734_);
v___x_736_ = lean_array_fset(v_as_716_, v_i_715_, v_a_730_);
lean_dec(v_i_715_);
v_i_715_ = v___x_735_;
v_as_716_ = v___x_736_;
goto _start;
}
else
{
lean_object* v___x_739_; lean_object* v___x_740_; 
lean_dec_ref(v_a_730_);
v___x_739_ = lean_unsigned_to_nat(1u);
v___x_740_ = lean_nat_add(v_i_715_, v___x_739_);
lean_dec(v_i_715_);
v_i_715_ = v___x_740_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_visitCode(lean_object* v_code_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_){
_start:
{
switch(lean_ptr_tag(v_code_764_))
{
case 0:
{
lean_object* v_decl_773_; lean_object* v_k_774_; lean_object* v_fvarId_775_; lean_object* v___x_776_; lean_object* v___y_777_; uint8_t v___y_778_; 
v_decl_773_ = lean_ctor_get(v_code_764_, 0);
v_k_774_ = lean_ctor_get(v_code_764_, 1);
v_fvarId_775_ = lean_ctor_get(v_decl_773_, 0);
lean_inc(v_fvarId_775_);
lean_inc(v_a_767_);
v___x_776_ = l_Lean_FVarIdSet_insert(v_a_767_, v_fvarId_775_);
lean_inc_ref(v_k_774_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_k_774_, v_a_765_, v_a_766_, v___x_776_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_777_ = _res.v0;
v___y_778_ = _res.v1;
}
lean_dec(v___x_776_);
if (v___y_778_ == 0)
{
size_t v___x_779_; size_t v___x_780_; uint8_t v___x_781_; 
v___x_779_ = lean_ptr_addr(v_k_774_);
v___x_780_ = lean_ptr_addr(v___y_777_);
v___x_781_ = lean_usize_dec_eq(v___x_779_, v___x_780_);
if (v___x_781_ == 0)
{
lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_789_; 
lean_inc_ref(v_decl_773_);
v_isSharedCheck_789_ = !lean_is_exclusive(v_code_764_);
if (v_isSharedCheck_789_ == 0)
{
lean_object* v_unused_790_; lean_object* v_unused_791_; 
v_unused_790_ = lean_ctor_get(v_code_764_, 1);
lean_dec(v_unused_790_);
v_unused_791_ = lean_ctor_get(v_code_764_, 0);
lean_dec(v_unused_791_);
v___x_783_ = v_code_764_;
v_isShared_784_ = v_isSharedCheck_789_;
goto v_resetjp_782_;
}
else
{
lean_dec(v_code_764_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_789_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v___x_786_; 
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 1, v___y_777_);
v___x_786_ = v___x_783_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_decl_773_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v___y_777_);
v___x_786_ = v_reuseFailAlloc_788_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
uint8_t v_tag_787_; 
v_tag_787_ = 0;
struct lean_results_1 _res = {v___x_786_, v_tag_787_};
return _res;
}
}
}
else
{
size_t v___x_792_; size_t v___x_793_; uint8_t v___x_794_; 
v___x_792_ = lean_ptr_addr(v_decl_773_);
v___x_793_ = lean_ptr_addr(v_decl_773_);
v___x_794_ = lean_usize_dec_eq(v___x_792_, v___x_793_);
if (v___x_794_ == 0)
{
lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_802_; 
lean_inc_ref(v_decl_773_);
v_isSharedCheck_802_ = !lean_is_exclusive(v_code_764_);
if (v_isSharedCheck_802_ == 0)
{
lean_object* v_unused_803_; lean_object* v_unused_804_; 
v_unused_803_ = lean_ctor_get(v_code_764_, 1);
lean_dec(v_unused_803_);
v_unused_804_ = lean_ctor_get(v_code_764_, 0);
lean_dec(v_unused_804_);
v___x_796_ = v_code_764_;
v_isShared_797_ = v_isSharedCheck_802_;
goto v_resetjp_795_;
}
else
{
lean_dec(v_code_764_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_802_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___x_799_; 
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 1, v___y_777_);
v___x_799_ = v___x_796_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v_decl_773_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v___y_777_);
v___x_799_ = v_reuseFailAlloc_801_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
uint8_t v_tag_800_; 
v_tag_800_ = 0;
struct lean_results_1 _res = {v___x_799_, v_tag_800_};
return _res;
}
}
}
else
{
uint8_t v_tag_805_; 
lean_dec(v___y_777_);
v_tag_805_ = 0;
struct lean_results_1 _res = {v_code_764_, v_tag_805_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_764_, 2);
struct lean_results_1 _res = {v___y_777_, v___y_778_};
return _res;
}
}
case 1:
{
lean_object* v_decl_806_; lean_object* v_k_807_; lean_object* v_declNew_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___f_823_; lean_object* v___y_824_; uint8_t v___y_825_; 
v_decl_806_ = lean_ctor_get(v_code_764_, 0);
v_k_807_ = lean_ctor_get(v_code_764_, 1);
lean_inc(v_a_767_);
v___f_823_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__0___boxed), 2, 1);
lean_closure_set(v___f_823_, 0, v_a_767_);
lean_inc_ref(v_decl_806_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitFunDecl(v_decl_806_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_824_ = _res.v0;
v___y_825_ = _res.v1;
}
if (v___y_825_ == 0)
{
lean_object* v___y_826_; uint8_t v___y_827_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_shouldLift___redArg(v___y_824_, v_a_765_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_826_ = _res.v0;
v___y_827_ = _res.v1;
}
if (v___y_827_ == 0)
{
uint8_t v___x_828_; 
v___x_828_ = lean_unbox(v___y_826_);
if (v___x_828_ == 0)
{
lean_object* v_fvarId_829_; lean_object* v___x_830_; lean_object* v___y_831_; uint8_t v___y_832_; 
lean_dec(v___y_826_);
lean_dec_ref(v___f_823_);
v_fvarId_829_ = lean_ctor_get(v___y_824_, 0);
lean_inc(v_fvarId_829_);
lean_inc(v_a_767_);
v___x_830_ = l_Lean_FVarIdSet_insert(v_a_767_, v_fvarId_829_);
lean_inc_ref(v_k_807_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_k_807_, v_a_765_, v_a_766_, v___x_830_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_831_ = _res.v0;
v___y_832_ = _res.v1;
}
lean_dec(v___x_830_);
if (v___y_832_ == 0)
{
size_t v___x_833_; size_t v___x_834_; uint8_t v___x_835_; 
v___x_833_ = lean_ptr_addr(v_k_807_);
v___x_834_ = lean_ptr_addr(v___y_831_);
v___x_835_ = lean_usize_dec_eq(v___x_833_, v___x_834_);
if (v___x_835_ == 0)
{
lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_843_; 
v_isSharedCheck_843_ = !lean_is_exclusive(v_code_764_);
if (v_isSharedCheck_843_ == 0)
{
lean_object* v_unused_844_; lean_object* v_unused_845_; 
v_unused_844_ = lean_ctor_get(v_code_764_, 1);
lean_dec(v_unused_844_);
v_unused_845_ = lean_ctor_get(v_code_764_, 0);
lean_dec(v_unused_845_);
v___x_837_ = v_code_764_;
v_isShared_838_ = v_isSharedCheck_843_;
goto v_resetjp_836_;
}
else
{
lean_dec(v_code_764_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_843_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___x_840_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v___y_831_);
lean_ctor_set(v___x_837_, 0, v___y_824_);
v___x_840_ = v___x_837_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v___y_824_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v___y_831_);
v___x_840_ = v_reuseFailAlloc_842_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
uint8_t v_tag_841_; 
v_tag_841_ = 0;
struct lean_results_1 _res = {v___x_840_, v_tag_841_};
return _res;
}
}
}
else
{
size_t v___x_846_; size_t v___x_847_; uint8_t v___x_848_; 
v___x_846_ = lean_ptr_addr(v_decl_806_);
v___x_847_ = lean_ptr_addr(v___y_824_);
v___x_848_ = lean_usize_dec_eq(v___x_846_, v___x_847_);
if (v___x_848_ == 0)
{
lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_856_; 
v_isSharedCheck_856_ = !lean_is_exclusive(v_code_764_);
if (v_isSharedCheck_856_ == 0)
{
lean_object* v_unused_857_; lean_object* v_unused_858_; 
v_unused_857_ = lean_ctor_get(v_code_764_, 1);
lean_dec(v_unused_857_);
v_unused_858_ = lean_ctor_get(v_code_764_, 0);
lean_dec(v_unused_858_);
v___x_850_ = v_code_764_;
v_isShared_851_ = v_isSharedCheck_856_;
goto v_resetjp_849_;
}
else
{
lean_dec(v_code_764_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_856_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_853_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___y_831_);
lean_ctor_set(v___x_850_, 0, v___y_824_);
v___x_853_ = v___x_850_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v___y_824_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v___y_831_);
v___x_853_ = v_reuseFailAlloc_855_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
uint8_t v_tag_854_; 
v_tag_854_ = 0;
struct lean_results_1 _res = {v___x_853_, v_tag_854_};
return _res;
}
}
}
else
{
uint8_t v_tag_859_; 
lean_dec(v___y_831_);
lean_dec(v___y_824_);
v_tag_859_ = 0;
struct lean_results_1 _res = {v_code_764_, v_tag_859_};
return _res;
}
}
}
else
{
lean_dec(v___y_824_);
lean_dec_ref_known(v_code_764_, 2);
struct lean_results_1 _res = {v___y_831_, v___y_832_};
return _res;
}
}
else
{
lean_object* v___f_860_; lean_object* v___y_861_; uint8_t v___y_862_; 
lean_inc_ref(v_k_807_);
lean_dec_ref_known(v_code_764_, 2);
v___f_860_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_LambdaLifting_visitCode___lam__1___boxed), 2, 1);
lean_closure_set(v___f_860_, 0, v___y_826_);
lean_inc(v___y_824_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_etaContractibleDecl_x3f(v___y_824_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_861_ = _res.v0;
v___y_862_ = _res.v1;
}
if (v___y_862_ == 0)
{
if (lean_obj_tag(v___y_861_) == 1)
{
lean_object* v_val_863_; 
lean_dec_ref(v___f_860_);
lean_dec(v___y_824_);
lean_dec_ref(v___f_823_);
v_val_863_ = lean_ctor_get(v___y_861_, 0);
lean_inc(v_val_863_);
lean_dec_ref_known(v___y_861_, 1);
v_declNew_809_ = v_val_863_;
v___y_810_ = v_a_765_;
v___y_811_ = v_a_766_;
v___y_812_ = v_a_767_;
v___y_813_ = v_a_768_;
v___y_814_ = v_a_769_;
v___y_815_ = v_a_770_;
v___y_816_ = v_a_771_;
goto v___jp_808_;
}
else
{
lean_object* v___x_864_; lean_object* v___y_865_; uint8_t v___y_866_; 
lean_dec(v___y_861_);
lean_inc(v___y_824_);
v___x_864_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Closure_collectFunDecl___boxed), 8, 1);
lean_closure_set(v___x_864_, 0, v___y_824_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_run___redArg(v___x_864_, v___f_823_, v___f_860_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_865_ = _res.v0;
v___y_866_ = _res.v1;
}
if (v___y_866_ == 0)
{
lean_object* v_snd_867_; lean_object* v_fst_868_; lean_object* v___y_869_; uint8_t v___y_870_; 
v_snd_867_ = lean_ctor_get(v___y_865_, 1);
lean_inc(v_snd_867_);
lean_dec(v___y_865_);
v_fst_868_ = lean_ctor_get(v_snd_867_, 0);
lean_inc(v_fst_868_);
lean_dec(v_snd_867_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_mkAuxDecl___redArg(v_fst_868_, v___y_824_, v_a_765_, v_a_766_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_869_ = _res.v0;
v___y_870_ = _res.v1;
}
if (v___y_870_ == 0)
{
v_declNew_809_ = v___y_869_;
v___y_810_ = v_a_765_;
v___y_811_ = v_a_766_;
v___y_812_ = v_a_767_;
v___y_813_ = v_a_768_;
v___y_814_ = v_a_769_;
v___y_815_ = v_a_770_;
v___y_816_ = v_a_771_;
goto v___jp_808_;
}
else
{
uint8_t v_tag_871_; 
lean_dec_ref(v_k_807_);
v_tag_871_ = 1;
struct lean_results_1 _res = {v___y_869_, v_tag_871_};
return _res;
}
}
else
{
uint8_t v_tag_872_; 
lean_dec(v___y_824_);
lean_dec_ref(v_k_807_);
v_tag_872_ = 1;
struct lean_results_1 _res = {v___y_865_, v_tag_872_};
return _res;
}
}
}
else
{
uint8_t v_tag_873_; 
lean_dec_ref(v___f_860_);
lean_dec(v___y_824_);
lean_dec_ref(v___f_823_);
lean_dec_ref(v_k_807_);
v_tag_873_ = 1;
struct lean_results_1 _res = {v___y_861_, v_tag_873_};
return _res;
}
}
}
else
{
uint8_t v_tag_874_; 
lean_dec(v___y_824_);
lean_dec_ref(v___f_823_);
lean_dec_ref_known(v_code_764_, 2);
v_tag_874_ = 1;
struct lean_results_1 _res = {v___y_826_, v_tag_874_};
return _res;
}
}
else
{
uint8_t v_tag_875_; 
lean_dec_ref(v___f_823_);
lean_dec_ref_known(v_code_764_, 2);
v_tag_875_ = 1;
struct lean_results_1 _res = {v___y_824_, v_tag_875_};
return _res;
}
v___jp_808_:
{
lean_object* v_fvarId_817_; lean_object* v___x_818_; lean_object* v___y_819_; uint8_t v___y_820_; 
v_fvarId_817_ = lean_ctor_get(v_declNew_809_, 0);
lean_inc(v_fvarId_817_);
lean_inc(v___y_812_);
v___x_818_ = l_Lean_FVarIdSet_insert(v___y_812_, v_fvarId_817_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_k_807_, v___y_810_, v___y_811_, v___x_818_, v___y_813_, v___y_814_, v___y_815_, v___y_816_);
v___y_819_ = _res.v0;
v___y_820_ = _res.v1;
}
lean_dec(v___x_818_);
if (v___y_820_ == 0)
{
lean_object* v___x_821_; uint8_t v_tag_822_; 
v___x_821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_821_, 0, v_declNew_809_);
lean_ctor_set(v___x_821_, 1, v___y_819_);
v_tag_822_ = 0;
struct lean_results_1 _res = {v___x_821_, v_tag_822_};
return _res;
}
else
{
lean_dec_ref(v_declNew_809_);
struct lean_results_1 _res = {v___y_819_, v___y_820_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_876_; lean_object* v_k_877_; lean_object* v___y_878_; uint8_t v___y_879_; 
v_decl_876_ = lean_ctor_get(v_code_764_, 0);
v_k_877_ = lean_ctor_get(v_code_764_, 1);
lean_inc_ref(v_decl_876_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitFunDecl(v_decl_876_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_878_ = _res.v0;
v___y_879_ = _res.v1;
}
if (v___y_879_ == 0)
{
lean_object* v_fvarId_880_; lean_object* v___x_881_; lean_object* v___y_882_; uint8_t v___y_883_; 
v_fvarId_880_ = lean_ctor_get(v___y_878_, 0);
lean_inc(v_fvarId_880_);
lean_inc(v_a_767_);
v___x_881_ = l_Lean_FVarIdSet_insert(v_a_767_, v_fvarId_880_);
lean_inc_ref(v_k_877_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_k_877_, v_a_765_, v_a_766_, v___x_881_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_882_ = _res.v0;
v___y_883_ = _res.v1;
}
lean_dec(v___x_881_);
if (v___y_883_ == 0)
{
size_t v___x_884_; size_t v___x_885_; uint8_t v___x_886_; 
v___x_884_ = lean_ptr_addr(v_k_877_);
v___x_885_ = lean_ptr_addr(v___y_882_);
v___x_886_ = lean_usize_dec_eq(v___x_884_, v___x_885_);
if (v___x_886_ == 0)
{
lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_894_; 
v_isSharedCheck_894_ = !lean_is_exclusive(v_code_764_);
if (v_isSharedCheck_894_ == 0)
{
lean_object* v_unused_895_; lean_object* v_unused_896_; 
v_unused_895_ = lean_ctor_get(v_code_764_, 1);
lean_dec(v_unused_895_);
v_unused_896_ = lean_ctor_get(v_code_764_, 0);
lean_dec(v_unused_896_);
v___x_888_ = v_code_764_;
v_isShared_889_ = v_isSharedCheck_894_;
goto v_resetjp_887_;
}
else
{
lean_dec(v_code_764_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_894_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v___x_891_; 
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 1, v___y_882_);
lean_ctor_set(v___x_888_, 0, v___y_878_);
v___x_891_ = v___x_888_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v___y_878_);
lean_ctor_set(v_reuseFailAlloc_893_, 1, v___y_882_);
v___x_891_ = v_reuseFailAlloc_893_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
uint8_t v_tag_892_; 
v_tag_892_ = 0;
struct lean_results_1 _res = {v___x_891_, v_tag_892_};
return _res;
}
}
}
else
{
size_t v___x_897_; size_t v___x_898_; uint8_t v___x_899_; 
v___x_897_ = lean_ptr_addr(v_decl_876_);
v___x_898_ = lean_ptr_addr(v___y_878_);
v___x_899_ = lean_usize_dec_eq(v___x_897_, v___x_898_);
if (v___x_899_ == 0)
{
lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_907_; 
v_isSharedCheck_907_ = !lean_is_exclusive(v_code_764_);
if (v_isSharedCheck_907_ == 0)
{
lean_object* v_unused_908_; lean_object* v_unused_909_; 
v_unused_908_ = lean_ctor_get(v_code_764_, 1);
lean_dec(v_unused_908_);
v_unused_909_ = lean_ctor_get(v_code_764_, 0);
lean_dec(v_unused_909_);
v___x_901_ = v_code_764_;
v_isShared_902_ = v_isSharedCheck_907_;
goto v_resetjp_900_;
}
else
{
lean_dec(v_code_764_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_907_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_904_; 
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v___y_882_);
lean_ctor_set(v___x_901_, 0, v___y_878_);
v___x_904_ = v___x_901_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_906_; 
v_reuseFailAlloc_906_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_906_, 0, v___y_878_);
lean_ctor_set(v_reuseFailAlloc_906_, 1, v___y_882_);
v___x_904_ = v_reuseFailAlloc_906_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
uint8_t v_tag_905_; 
v_tag_905_ = 0;
struct lean_results_1 _res = {v___x_904_, v_tag_905_};
return _res;
}
}
}
else
{
uint8_t v_tag_910_; 
lean_dec(v___y_882_);
lean_dec(v___y_878_);
v_tag_910_ = 0;
struct lean_results_1 _res = {v_code_764_, v_tag_910_};
return _res;
}
}
}
else
{
lean_dec(v___y_878_);
lean_dec_ref_known(v_code_764_, 2);
struct lean_results_1 _res = {v___y_882_, v___y_883_};
return _res;
}
}
else
{
uint8_t v_tag_911_; 
lean_dec_ref_known(v_code_764_, 2);
v_tag_911_ = 1;
struct lean_results_1 _res = {v___y_878_, v_tag_911_};
return _res;
}
}
case 4:
{
lean_object* v_cases_912_; lean_object* v_typeName_913_; lean_object* v_resultType_914_; lean_object* v_discr_915_; lean_object* v_alts_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_940_; 
v_cases_912_ = lean_ctor_get(v_code_764_, 0);
lean_inc_ref(v_cases_912_);
v_typeName_913_ = lean_ctor_get(v_cases_912_, 0);
v_resultType_914_ = lean_ctor_get(v_cases_912_, 1);
v_discr_915_ = lean_ctor_get(v_cases_912_, 2);
v_alts_916_ = lean_ctor_get(v_cases_912_, 3);
v_isSharedCheck_940_ = !lean_is_exclusive(v_cases_912_);
if (v_isSharedCheck_940_ == 0)
{
v___x_918_ = v_cases_912_;
v_isShared_919_ = v_isSharedCheck_940_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_alts_916_);
lean_inc(v_discr_915_);
lean_inc(v_resultType_914_);
lean_inc(v_typeName_913_);
lean_dec(v_cases_912_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_940_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___y_921_; uint8_t v___y_922_; 
v___x_920_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_916_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__3(v___x_920_, v_alts_916_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
if (v___y_922_ == 0)
{
size_t v___x_923_; size_t v___x_924_; uint8_t v___x_925_; 
v___x_923_ = lean_ptr_addr(v_alts_916_);
lean_dec_ref(v_alts_916_);
v___x_924_ = lean_ptr_addr(v___y_921_);
v___x_925_ = lean_usize_dec_eq(v___x_923_, v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_936_; 
v_isSharedCheck_936_ = !lean_is_exclusive(v_code_764_);
if (v_isSharedCheck_936_ == 0)
{
lean_object* v_unused_937_; 
v_unused_937_ = lean_ctor_get(v_code_764_, 0);
lean_dec(v_unused_937_);
v___x_927_ = v_code_764_;
v_isShared_928_ = v_isSharedCheck_936_;
goto v_resetjp_926_;
}
else
{
lean_dec(v_code_764_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_936_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v___x_930_; 
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 3, v___y_921_);
v___x_930_ = v___x_918_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_typeName_913_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v_resultType_914_);
lean_ctor_set(v_reuseFailAlloc_935_, 2, v_discr_915_);
lean_ctor_set(v_reuseFailAlloc_935_, 3, v___y_921_);
v___x_930_ = v_reuseFailAlloc_935_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
lean_object* v___x_932_; 
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 0, v___x_930_);
v___x_932_ = v___x_927_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_930_);
v___x_932_ = v_reuseFailAlloc_934_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
uint8_t v_tag_933_; 
v_tag_933_ = 0;
struct lean_results_1 _res = {v___x_932_, v_tag_933_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_938_; 
lean_dec(v___y_921_);
lean_del_object(v___x_918_);
lean_dec(v_discr_915_);
lean_dec_ref(v_resultType_914_);
lean_dec(v_typeName_913_);
v_tag_938_ = 0;
struct lean_results_1 _res = {v_code_764_, v_tag_938_};
return _res;
}
}
else
{
uint8_t v_tag_939_; 
lean_del_object(v___x_918_);
lean_dec_ref(v_alts_916_);
lean_dec(v_discr_915_);
lean_dec_ref(v_resultType_914_);
lean_dec(v_typeName_913_);
lean_dec_ref_known(v_code_764_, 1);
v_tag_939_ = 1;
struct lean_results_1 _res = {v___y_921_, v_tag_939_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_941_; 
v_tag_941_ = 0;
struct lean_results_1 _res = {v_code_764_, v_tag_941_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_visitFunDecl(lean_object* v_funDecl_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_){
_start:
{
lean_object* v_params_951_; lean_object* v_type_952_; lean_object* v_value_953_; uint8_t v___x_954_; lean_object* v___y_956_; lean_object* v___x_962_; lean_object* v___x_963_; uint8_t v___x_964_; 
v_params_951_ = lean_ctor_get(v_funDecl_942_, 2);
lean_inc_ref(v_params_951_);
v_type_952_ = lean_ctor_get(v_funDecl_942_, 3);
lean_inc_ref(v_type_952_);
v_value_953_ = lean_ctor_get(v_funDecl_942_, 4);
v___x_954_ = 0;
v___x_962_ = lean_unsigned_to_nat(0u);
v___x_963_ = lean_array_get_size(v_params_951_);
v___x_964_ = lean_nat_dec_lt(v___x_962_, v___x_963_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; 
lean_inc_ref(v_value_953_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_value_953_, v_a_943_, v_a_944_, v_a_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_);
v___x_965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_965_, 0, _res.v0);
}
v___y_956_ = v___x_965_;
goto v___jp_955_;
}
else
{
size_t v___x_966_; size_t v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_966_ = ((size_t)0ULL);
v___x_967_ = lean_usize_of_nat(v___x_963_);
lean_inc(v_a_945_);
v___x_968_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LambdaLifting_visitFunDecl_spec__0(v_params_951_, v___x_966_, v___x_967_, v_a_945_);
lean_inc_ref(v_value_953_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_value_953_, v_a_943_, v_a_944_, v___x_968_, v_a_946_, v_a_947_, v_a_948_, v_a_949_);
v___x_969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_969_, 0, _res.v0);
}
lean_dec(v___x_968_);
v___y_956_ = v___x_969_;
goto v___jp_955_;
}
v___jp_955_:
{
if (lean_ptr_tag(v___y_956_) == 0)
{
lean_object* v_a_957_; 
v_a_957_ = lean_ctor_get(v___y_956_, 0);
lean_inc(v_a_957_);
lean_dec_ref_known(v___y_956_, 1);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_954_, v_funDecl_942_, v_type_952_, v_params_951_, v_a_957_, v_a_947_);
}
else
{
lean_object* v_a_960_; uint8_t v_tag_961_; 
lean_dec_ref(v_type_952_);
lean_dec_ref(v_params_951_);
lean_dec_ref(v_funDecl_942_);
v_a_960_ = lean_ctor_get(v___y_956_, 0);
lean_inc(v_a_960_);
lean_dec_ref_known(v___y_956_, 1);
v_tag_961_ = 1;
struct lean_results_1 _res = {v_a_960_, v_tag_961_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_visitFunDecl___boxed(lean_object* v_funDecl_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_){
_start:
{
lean_object* v_res_979_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitFunDecl(v_funDecl_970_, v_a_971_, v_a_972_, v_a_973_, v_a_974_, v_a_975_, v_a_976_, v_a_977_);
v_res_979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_979_, 0, _res.v0);
}
lean_dec(v_a_977_);
lean_dec_ref(v_a_976_);
lean_dec(v_a_975_);
lean_dec_ref(v_a_974_);
lean_dec(v_a_973_);
lean_dec(v_a_972_);
lean_dec_ref(v_a_971_);
return v_res_979_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__3___boxed(lean_object* v_i_980_, lean_object* v_as_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
lean_object* v_res_990_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__3(v_i_980_, v_as_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
v_res_990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_990_, 0, _res.v0);
}
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v___y_984_);
lean_dec(v___y_983_);
lean_dec_ref(v___y_982_);
return v_res_990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_visitCode___boxed(lean_object* v_code_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_){
_start:
{
lean_object* v_res_1000_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_visitCode(v_code_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_, v_a_997_, v_a_998_);
v_res_1000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1000_, 0, _res.v0);
}
lean_dec(v_a_998_);
lean_dec_ref(v_a_997_);
lean_dec(v_a_996_);
lean_dec_ref(v_a_995_);
lean_dec(v_a_994_);
lean_dec(v_a_993_);
lean_dec_ref(v_a_992_);
return v_res_1000_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2(lean_object* v_00_u03b2_1001_, lean_object* v_k_1002_, lean_object* v_t_1003_){
_start:
{
uint8_t v___x_1004_; 
v___x_1004_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2___redArg(v_k_1002_, v_t_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2___boxed(lean_object* v_00_u03b2_1005_, lean_object* v_k_1006_, lean_object* v_t_1007_){
_start:
{
uint8_t v_res_1008_; lean_object* v_r_1009_; 
v_res_1008_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_LambdaLifting_visitCode_spec__2(v_00_u03b2_1005_, v_k_1006_, v_t_1007_);
lean_dec(v_t_1007_);
lean_dec(v_k_1006_);
v_r_1009_ = lean_box(v_res_1008_);
return v_r_1009_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___redArg(lean_object* v_f_1010_, lean_object* v_v_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
if (lean_ptr_tag(v_v_1011_) == 0)
{
lean_object* v_code_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1032_; 
v_code_1020_ = lean_ctor_get(v_v_1011_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v_v_1011_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1022_ = v_v_1011_;
v_isShared_1023_ = v_isSharedCheck_1032_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_code_1020_);
lean_dec(v_v_1011_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1032_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___x_1024_; 
lean_inc(v___y_1018_);
lean_inc_ref(v___y_1017_);
lean_inc(v___y_1016_);
lean_inc_ref(v___y_1015_);
lean_inc(v___y_1014_);
lean_inc(v___y_1013_);
lean_inc_ref(v___y_1012_);
v___x_1024_ = lean_apply_9(v_f_1010_, v_code_1020_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, lean_box(0));
if (lean_ptr_tag(v___x_1024_) == 0)
{
lean_object* v_a_1025_; lean_object* v___x_1027_; 
v_a_1025_ = lean_ctor_get(v___x_1024_, 0);
lean_inc(v_a_1025_);
lean_dec_ref_known(v___x_1024_, 1);
if (v_isShared_1023_ == 0)
{
lean_ctor_set(v___x_1022_, 0, v_a_1025_);
v___x_1027_ = v___x_1022_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v_a_1025_);
v___x_1027_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
uint8_t v_tag_1028_; 
v_tag_1028_ = 0;
struct lean_results_1 _res = {v___x_1027_, v_tag_1028_};
return _res;
}
}
else
{
lean_object* v_a_1030_; uint8_t v_tag_1031_; 
lean_del_object(v___x_1022_);
v_a_1030_ = lean_ctor_get(v___x_1024_, 0);
lean_inc(v_a_1030_);
lean_dec_ref_known(v___x_1024_, 1);
v_tag_1031_ = 1;
struct lean_results_1 _res = {v_a_1030_, v_tag_1031_};
return _res;
}
}
}
else
{
uint8_t v_tag_1033_; 
lean_dec_ref(v_f_1010_);
v_tag_1033_ = 0;
struct lean_results_1 _res = {v_v_1011_, v_tag_1033_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___redArg___boxed(lean_object* v_f_1034_, lean_object* v_v_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_){
_start:
{
lean_object* v_res_1044_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___redArg(v_f_1034_, v_v_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
v_res_1044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1044_, 0, _res.v0);
}
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
return v_res_1044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0(uint8_t v_pu_1045_, lean_object* v_f_1046_, lean_object* v_v_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___redArg(v_f_1046_, v_v_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___boxed(lean_object* v_pu_1058_, lean_object* v_f_1059_, lean_object* v_v_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
uint8_t v_pu_boxed_1069_; lean_object* v_res_1070_; 
v_pu_boxed_1069_ = lean_unbox(v_pu_1058_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0(v_pu_boxed_1069_, v_f_1059_, v_v_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
v_res_1070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1070_, 0, _res.v0);
}
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec(v___y_1063_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
return v_res_1070_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LambdaLifting_main(lean_object* v_decl_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_){
_start:
{
lean_object* v_toSignature_1081_; lean_object* v_value_1082_; uint8_t v_recursive_1083_; lean_object* v_inlineAttr_x3f_1084_; lean_object* v___x_1086_; uint8_t v_isShared_1087_; uint8_t v_isSharedCheck_1107_; 
v_toSignature_1081_ = lean_ctor_get(v_decl_1072_, 0);
v_value_1082_ = lean_ctor_get(v_decl_1072_, 1);
v_recursive_1083_ = lean_ctor_get_uint8(v_decl_1072_, sizeof(void*)*3);
v_inlineAttr_x3f_1084_ = lean_ctor_get(v_decl_1072_, 2);
v_isSharedCheck_1107_ = !lean_is_exclusive(v_decl_1072_);
if (v_isSharedCheck_1107_ == 0)
{
v___x_1086_ = v_decl_1072_;
v_isShared_1087_ = v_isSharedCheck_1107_;
goto v_resetjp_1085_;
}
else
{
lean_inc(v_inlineAttr_x3f_1084_);
lean_inc(v_value_1082_);
lean_inc(v_toSignature_1081_);
lean_dec(v_decl_1072_);
v___x_1086_ = lean_box(0);
v_isShared_1087_ = v_isSharedCheck_1107_;
goto v_resetjp_1085_;
}
v_resetjp_1085_:
{
lean_object* v___y_1089_; lean_object* v_params_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; uint8_t v___x_1101_; 
v_params_1097_ = lean_ctor_get(v_toSignature_1081_, 3);
v___x_1098_ = ((lean_object*)(l_Lean_Compiler_LCNF_LambdaLifting_main___closed__0));
v___x_1099_ = lean_unsigned_to_nat(0u);
v___x_1100_ = lean_array_get_size(v_params_1097_);
v___x_1101_ = lean_nat_dec_lt(v___x_1099_, v___x_1100_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___redArg(v___x_1098_, v_value_1082_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_);
v___x_1102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1102_, 0, _res.v0);
}
v___y_1089_ = v___x_1102_;
goto v___jp_1088_;
}
else
{
size_t v___x_1103_; size_t v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1103_ = ((size_t)0ULL);
v___x_1104_ = lean_usize_of_nat(v___x_1100_);
lean_inc(v_a_1075_);
v___x_1105_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LambdaLifting_visitFunDecl_spec__0(v_params_1097_, v___x_1103_, v___x_1104_, v_a_1075_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_LambdaLifting_main_spec__0___redArg(v___x_1098_, v_value_1082_, v_a_1073_, v_a_1074_, v___x_1105_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_);
v___x_1106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1106_, 0, _res.v0);
}
lean_dec(v___x_1105_);
v___y_1089_ = v___x_1106_;
goto v___jp_1088_;
}
v___jp_1088_:
{
if (lean_ptr_tag(v___y_1089_) == 0)
{
lean_object* v_a_1090_; lean_object* v___x_1092_; 
v_a_1090_ = lean_ctor_get(v___y_1089_, 0);
lean_inc(v_a_1090_);
lean_dec_ref_known(v___y_1089_, 1);
if (v_isShared_1087_ == 0)
{
lean_ctor_set(v___x_1086_, 1, v_a_1090_);
v___x_1092_ = v___x_1086_;
goto v_reusejp_1091_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_toSignature_1081_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v_a_1090_);
lean_ctor_set(v_reuseFailAlloc_1094_, 2, v_inlineAttr_x3f_1084_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3, v_recursive_1083_);
v___x_1092_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1091_;
}
v_reusejp_1091_:
{
uint8_t v_tag_1093_; 
v_tag_1093_ = 0;
struct lean_results_1 _res = {v___x_1092_, v_tag_1093_};
return _res;
}
}
else
{
lean_object* v_a_1095_; uint8_t v_tag_1096_; 
lean_del_object(v___x_1086_);
lean_dec(v_inlineAttr_x3f_1084_);
lean_dec_ref(v_toSignature_1081_);
v_a_1095_ = lean_ctor_get(v___y_1089_, 0);
lean_inc(v_a_1095_);
lean_dec_ref_known(v___y_1089_, 1);
v_tag_1096_ = 1;
struct lean_results_1 _res = {v_a_1095_, v_tag_1096_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LambdaLifting_main___boxed(lean_object* v_decl_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_){
_start:
{
lean_object* v_res_1117_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_main(v_decl_1108_, v_a_1109_, v_a_1110_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_, v_a_1115_);
v_res_1117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1117_, 0, _res.v0);
}
lean_dec(v_a_1115_);
lean_dec_ref(v_a_1114_);
lean_dec(v_a_1113_);
lean_dec_ref(v_a_1112_);
lean_dec(v_a_1111_);
lean_dec(v_a_1110_);
lean_dec_ref(v_a_1109_);
return v_res_1117_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_lambdaLifting(lean_object* v_decl_1123_, uint8_t v_liftInstParamOnly_1124_, uint8_t v_allowEtaContraction_1125_, lean_object* v_suffix_1126_, uint8_t v_inheritInlineAttrs_1127_, lean_object* v_minSize_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_){
_start:
{
lean_object* v___x_1134_; lean_object* v_ctx_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; 
v___x_1134_ = lean_box(1);
lean_inc_ref(v_decl_1123_);
v_ctx_1135_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_ctx_1135_, 0, v_suffix_1126_);
lean_ctor_set(v_ctx_1135_, 1, v_decl_1123_);
lean_ctor_set(v_ctx_1135_, 2, v_minSize_1128_);
lean_ctor_set_uint8(v_ctx_1135_, sizeof(void*)*3, v_liftInstParamOnly_1124_);
lean_ctor_set_uint8(v_ctx_1135_, sizeof(void*)*3 + 1, v_inheritInlineAttrs_1127_);
lean_ctor_set_uint8(v_ctx_1135_, sizeof(void*)*3 + 2, v_allowEtaContraction_1125_);
v___x_1136_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_lambdaLifting___closed__1));
v___x_1137_ = lean_st_mk_ref(v___x_1136_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LambdaLifting_main(v_decl_1123_, v_ctx_1135_, v___x_1137_, v___x_1134_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
lean_dec_ref_known(v_ctx_1135_, 3);
if (v___y_1139_ == 0)
{
lean_object* v___x_1140_; lean_object* v_decls_1141_; lean_object* v___x_1142_; uint8_t v_tag_1143_; 
v___x_1140_ = lean_st_ref_get(v___x_1137_);
lean_dec(v___x_1137_);
v_decls_1141_ = lean_ctor_get(v___x_1140_, 0);
lean_inc_ref(v_decls_1141_);
lean_dec(v___x_1140_);
v___x_1142_ = lean_array_push(v_decls_1141_, v___y_1138_);
v_tag_1143_ = 0;
struct lean_results_1 _res = {v___x_1142_, v_tag_1143_};
return _res;
}
else
{
uint8_t v_tag_1144_; 
lean_dec(v___x_1137_);
v_tag_1144_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1144_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_lambdaLifting___boxed(lean_object* v_decl_1145_, lean_object* v_liftInstParamOnly_1146_, lean_object* v_allowEtaContraction_1147_, lean_object* v_suffix_1148_, lean_object* v_inheritInlineAttrs_1149_, lean_object* v_minSize_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_){
_start:
{
uint8_t v_liftInstParamOnly_boxed_1156_; uint8_t v_allowEtaContraction_boxed_1157_; uint8_t v_inheritInlineAttrs_boxed_1158_; lean_object* v_res_1159_; 
v_liftInstParamOnly_boxed_1156_ = lean_unbox(v_liftInstParamOnly_1146_);
v_allowEtaContraction_boxed_1157_ = lean_unbox(v_allowEtaContraction_1147_);
v_inheritInlineAttrs_boxed_1158_ = lean_unbox(v_inheritInlineAttrs_1149_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_lambdaLifting(v_decl_1145_, v_liftInstParamOnly_boxed_1156_, v_allowEtaContraction_boxed_1157_, v_suffix_1148_, v_inheritInlineAttrs_boxed_1158_, v_minSize_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_);
v_res_1159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1159_, 0, _res.v0);
}
lean_dec(v_a_1154_);
lean_dec_ref(v_a_1153_);
lean_dec(v_a_1152_);
lean_dec_ref(v_a_1151_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0(lean_object* v_as_1163_, size_t v_i_1164_, size_t v_stop_1165_, lean_object* v_b_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_){
_start:
{
uint8_t v___x_1172_; 
v___x_1172_ = lean_usize_dec_eq(v_i_1164_, v_stop_1165_);
if (v___x_1172_ == 0)
{
lean_object* v___x_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; lean_object* v___x_1176_; lean_object* v___y_1177_; uint8_t v___y_1178_; 
v___x_1173_ = lean_unsigned_to_nat(0u);
v___x_1174_ = lean_array_uget_borrowed(v_as_1163_, v_i_1164_);
v___x_1175_ = 1;
v___x_1176_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___closed__1));
lean_inc(v___x_1174_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_lambdaLifting(v___x_1174_, v___x_1172_, v___x_1175_, v___x_1176_, v___x_1172_, v___x_1173_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
v___y_1177_ = _res.v0;
v___y_1178_ = _res.v1;
}
if (v___y_1178_ == 0)
{
lean_object* v___x_1179_; size_t v___x_1180_; size_t v___x_1181_; 
v___x_1179_ = l_Array_append___redArg(v_b_1166_, v___y_1177_);
lean_dec(v___y_1177_);
v___x_1180_ = ((size_t)1ULL);
v___x_1181_ = lean_usize_add(v_i_1164_, v___x_1180_);
v_i_1164_ = v___x_1181_;
v_b_1166_ = v___x_1179_;
goto _start;
}
else
{
lean_dec_ref(v_b_1166_);
struct lean_results_1 _res = {v___y_1177_, v___y_1178_};
return _res;
}
}
else
{
uint8_t v_tag_1184_; 
v_tag_1184_ = 0;
struct lean_results_1 _res = {v_b_1166_, v_tag_1184_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0___boxed(lean_object* v_as_1185_, lean_object* v_i_1186_, lean_object* v_stop_1187_, lean_object* v_b_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
size_t v_i_boxed_1194_; size_t v_stop_boxed_1195_; lean_object* v_res_1196_; 
v_i_boxed_1194_ = lean_unbox_usize(v_i_1186_);
lean_dec(v_i_1186_);
v_stop_boxed_1195_ = lean_unbox_usize(v_stop_1187_);
lean_dec(v_stop_1187_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0(v_as_1185_, v_i_boxed_1194_, v_stop_boxed_1195_, v_b_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
v_res_1196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1196_, 0, _res.v0);
}
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec_ref(v_as_1185_);
return v_res_1196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_lambdaLifting___lam__0(lean_object* v___x_1197_, lean_object* v_decls_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v___x_1204_ = lean_mk_empty_array_with_capacity(v___x_1197_);
v___x_1205_ = lean_array_get_size(v_decls_1198_);
v___x_1206_ = lean_nat_dec_lt(v___x_1197_, v___x_1205_);
if (v___x_1206_ == 0)
{
uint8_t v_tag_1207_; 
v_tag_1207_ = 0;
struct lean_results_1 _res = {v___x_1204_, v_tag_1207_};
return _res;
}
else
{
size_t v___x_1208_; size_t v___x_1209_; 
v___x_1208_ = ((size_t)0ULL);
v___x_1209_ = lean_usize_of_nat(v___x_1205_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_lambdaLifting_spec__0(v_decls_1198_, v___x_1208_, v___x_1209_, v___x_1204_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_lambdaLifting___lam__0___boxed(lean_object* v___x_1212_, lean_object* v_decls_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
lean_object* v_res_1219_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_lambdaLifting___lam__0(v___x_1212_, v_decls_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_);
v_res_1219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1219_, 0, _res.v0);
}
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec_ref(v___y_1214_);
lean_dec_ref(v_decls_1213_);
lean_dec(v___x_1212_);
return v_res_1219_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0___redArg(lean_object* v_declName_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v___x_1235_; lean_object* v_env_1236_; uint8_t v___x_1237_; uint8_t v_tag_1238_; lean_object* v___x_1239_; 
v___x_1235_ = lean_st_ref_get(v___y_1233_);
v_env_1236_ = lean_ctor_get(v___x_1235_, 0);
lean_inc_ref(v_env_1236_);
lean_dec(v___x_1235_);
v___x_1237_ = l_Lean_isInstanceReducibleCore(v_env_1236_, v_declName_1232_);
lean_dec_ref(v_env_1236_);
v_tag_1238_ = 0;
v___x_1239_ = lean_box(v___x_1237_);
struct lean_results_1 _res = {v___x_1239_, v_tag_1238_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0___redArg___boxed(lean_object* v_declName_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v_res_1243_; 
{
struct lean_results_1 _res = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0___redArg(v_declName_1240_, v___y_1241_);
v_res_1243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1243_, 0, _res.v0);
}
lean_dec(v___y_1241_);
return v_res_1243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0(lean_object* v_declName_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
return l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0___redArg(v_declName_1244_, v___y_1248_);
}
}
LEAN_EXPORT lean_object* l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0___boxed(lean_object* v_declName_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_){
_start:
{
lean_object* v_res_1258_; 
{
struct lean_results_1 _res = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0(v_declName_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_);
v_res_1258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1258_, 0, _res.v0);
}
lean_dec(v___y_1256_);
lean_dec_ref(v___y_1255_);
lean_dec(v___y_1254_);
lean_dec_ref(v___y_1253_);
return v_res_1258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1(lean_object* v_as_1262_, size_t v_i_1263_, size_t v_stop_1264_, lean_object* v_b_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
lean_object* v_a_1272_; uint8_t v___x_1277_; 
v___x_1277_ = lean_usize_dec_eq(v_i_1263_, v_stop_1264_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1278_; lean_object* v_toSignature_1279_; lean_object* v_name_1280_; lean_object* v___x_1281_; lean_object* v___y_1282_; uint8_t v___y_1283_; 
v___x_1278_ = lean_array_uget_borrowed(v_as_1262_, v_i_1263_);
v_toSignature_1279_ = lean_ctor_get(v___x_1278_, 0);
v_name_1280_ = lean_ctor_get(v_toSignature_1279_, 0);
v___x_1281_ = lean_unsigned_to_nat(0u);
lean_inc(v_name_1280_);
{
struct lean_results_1 _res = l_Lean_isInstanceReducible___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__0___redArg(v_name_1280_, v___y_1269_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
if (v___y_1283_ == 0)
{
uint8_t v___x_1286_; 
v___x_1286_ = l_Lean_Compiler_LCNF_Decl_inlineable___redArg(v___x_1278_);
if (v___x_1286_ == 0)
{
uint8_t v___x_1287_; 
v___x_1287_ = lean_unbox(v___y_1282_);
lean_dec(v___y_1282_);
if (v___x_1287_ == 0)
{
uint8_t v___x_1288_; lean_object* v___x_1289_; lean_object* v___y_1290_; uint8_t v___y_1291_; 
v___x_1288_ = 1;
v___x_1289_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___closed__1));
lean_inc(v___x_1278_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_lambdaLifting(v___x_1278_, v___x_1288_, v___x_1277_, v___x_1289_, v___x_1277_, v___x_1281_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_);
v___y_1290_ = _res.v0;
v___y_1291_ = _res.v1;
}
if (v___y_1291_ == 0)
{
lean_object* v___x_1292_; 
v___x_1292_ = l_Array_append___redArg(v_b_1265_, v___y_1290_);
lean_dec(v___y_1290_);
v_a_1272_ = v___x_1292_;
goto v___jp_1271_;
}
else
{
lean_dec_ref(v_b_1265_);
struct lean_results_1 _res = {v___y_1290_, v___y_1291_};
return _res;
}
}
else
{
goto v___jp_1284_;
}
}
else
{
lean_dec(v___y_1282_);
goto v___jp_1284_;
}
v___jp_1284_:
{
lean_object* v___x_1285_; 
lean_inc(v___x_1278_);
v___x_1285_ = lean_array_push(v_b_1265_, v___x_1278_);
v_a_1272_ = v___x_1285_;
goto v___jp_1271_;
}
}
else
{
uint8_t v_tag_1293_; 
lean_dec_ref(v_b_1265_);
v_tag_1293_ = 1;
struct lean_results_1 _res = {v___y_1282_, v_tag_1293_};
return _res;
}
}
else
{
uint8_t v_tag_1294_; 
v_tag_1294_ = 0;
struct lean_results_1 _res = {v_b_1265_, v_tag_1294_};
return _res;
}
v___jp_1271_:
{
size_t v___x_1273_; size_t v___x_1274_; 
v___x_1273_ = ((size_t)1ULL);
v___x_1274_ = lean_usize_add(v_i_1263_, v___x_1273_);
v_i_1263_ = v___x_1274_;
v_b_1265_ = v_a_1272_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1___boxed(lean_object* v_as_1295_, lean_object* v_i_1296_, lean_object* v_stop_1297_, lean_object* v_b_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
size_t v_i_boxed_1304_; size_t v_stop_boxed_1305_; lean_object* v_res_1306_; 
v_i_boxed_1304_ = lean_unbox_usize(v_i_1296_);
lean_dec(v_i_1296_);
v_stop_boxed_1305_ = lean_unbox_usize(v_stop_1297_);
lean_dec(v_stop_1297_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1(v_as_1295_, v_i_boxed_1304_, v_stop_boxed_1305_, v_b_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_);
v_res_1306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1306_, 0, _res.v0);
}
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec_ref(v_as_1295_);
return v_res_1306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_eagerLambdaLifting___lam__0(lean_object* v___x_1307_, lean_object* v_decls_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; uint8_t v___x_1316_; 
v___x_1314_ = lean_mk_empty_array_with_capacity(v___x_1307_);
v___x_1315_ = lean_array_get_size(v_decls_1308_);
v___x_1316_ = lean_nat_dec_lt(v___x_1307_, v___x_1315_);
if (v___x_1316_ == 0)
{
uint8_t v_tag_1317_; 
v_tag_1317_ = 0;
struct lean_results_1 _res = {v___x_1314_, v_tag_1317_};
return _res;
}
else
{
size_t v___x_1318_; size_t v___x_1319_; 
v___x_1318_ = ((size_t)0ULL);
v___x_1319_ = lean_usize_of_nat(v___x_1315_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_eagerLambdaLifting_spec__1(v_decls_1308_, v___x_1318_, v___x_1319_, v___x_1314_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eagerLambdaLifting___lam__0___boxed(lean_object* v___x_1322_, lean_object* v_decls_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_){
_start:
{
lean_object* v_res_1329_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eagerLambdaLifting___lam__0(v___x_1322_, v_decls_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_);
v_res_1329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1329_, 0, _res.v0);
}
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec_ref(v_decls_1323_);
lean_dec(v___x_1322_);
return v_res_1329_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1397_ = lean_unsigned_to_nat(4205464346u);
v___x_1398_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_));
v___x_1399_ = l_Lean_Name_num___override(v___x_1398_, v___x_1397_);
return v___x_1399_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1401_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_));
v___x_1402_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_);
v___x_1403_ = l_Lean_Name_str___override(v___x_1402_, v___x_1401_);
return v___x_1403_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1405_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_));
v___x_1406_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_);
v___x_1407_ = l_Lean_Name_str___override(v___x_1406_, v___x_1405_);
return v___x_1407_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1408_ = lean_unsigned_to_nat(2u);
v___x_1409_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_);
v___x_1410_ = l_Lean_Name_num___override(v___x_1409_, v___x_1408_);
return v___x_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1415_; uint8_t v___x_1416_; lean_object* v___x_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; 
v___x_1415_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_));
v___x_1416_ = 1;
v___x_1417_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_);
{
struct lean_results_1 _res = l_Lean_registerTraceClass(v___x_1415_, v___x_1416_, v___x_1417_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
lean_object* v___x_1420_; 
lean_dec(v___y_1418_);
v___x_1420_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_1420_, v___x_1416_, v___x_1417_);
}
else
{
struct lean_results_1 _res = {v___y_1418_, v___y_1419_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2____boxed(lean_object* v_a_1423_){
_start:
{
lean_object* v_res_1424_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2_();
v_res_1424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1424_, 0, _res.v0);
}
return v_res_1424_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Closure(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_MonadScope(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Level(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_AuxDeclCache(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_LambdaLifting(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_MonadScope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_AuxDeclCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_LambdaLifting_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_LambdaLifting_4205464346____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_LambdaLifting(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Closure(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_MonadScope(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Level(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_AuxDeclCache(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_LambdaLifting(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_MonadScope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Level(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_AuxDeclCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_LambdaLifting(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_LambdaLifting(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_LambdaLifting(builtin);
}
#ifdef __cplusplus
}
#endif
