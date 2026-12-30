// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.InlineProj
// Imports: public import Lean.Compiler.LCNF.Simp.SimpM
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
lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getDeclAt_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Phase_toPurity(uint8_t);
lean_object* l_Lean_Compiler_LCNF_Decl_getArity___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_instantiateParamsLevelParams(uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
extern lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
lean_object* l_Lean_Compiler_LCNF_Code_collectUsed(uint8_t, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Compiler_LCNF_CodeDecl_fvarId(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_CodeDecl_collectUsed(uint8_t, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Code_instantiateValueLevelParams(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_betaReduce(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDeclErased(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instInhabitedOfPure___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_isClass_x3f___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_LetValue_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCodeDecls(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_splitCode(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__0(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Compiler.LCNF.Simp.InlineProj"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 96, .m_capacity = 96, .m_length = 95, .m_data = "_private.Lean.Compiler.LCNF.Simp.InlineProj.0.Lean.Compiler.LCNF.Simp.inlineProjInst\?.pruneCode"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 92, .m_capacity = 92, .m_length = 91, .m_data = "_private.Lean.Compiler.LCNF.Simp.InlineProj.0.Lean.Compiler.LCNF.Simp.inlineProjInst\?.visit"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visitCode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visitCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineProjInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineProjInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0___redArg(lean_object* v_val_1_, lean_object* v_i_2_, size_t v_sz_3_, size_t v_i_4_, lean_object* v_bs_5_){
_start:
{
uint8_t v___x_6_; 
v___x_6_ = lean_usize_dec_lt(v_i_4_, v_sz_3_);
if (v___x_6_ == 0)
{
return v_bs_5_;
}
else
{
lean_object* v_v_7_; lean_object* v_numParams_8_; lean_object* v___x_9_; lean_object* v_bs_x27_10_; lean_object* v___y_12_; lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v___x_19_; 
v_v_7_ = lean_array_uget(v_bs_5_, v_i_4_);
v_numParams_8_ = lean_ctor_get(v_val_1_, 3);
v___x_9_ = lean_unsigned_to_nat(0u);
v_bs_x27_10_ = lean_array_uset(v_bs_5_, v_i_4_, v___x_9_);
v___x_17_ = lean_usize_to_nat(v_i_4_);
v___x_18_ = lean_nat_add(v_numParams_8_, v_i_2_);
v___x_19_ = lean_nat_dec_eq(v___x_17_, v___x_18_);
lean_dec(v___x_18_);
lean_dec(v___x_17_);
if (v___x_19_ == 0)
{
lean_object* v___x_20_; 
lean_dec(v_v_7_);
v___x_20_ = lean_box(0);
v___y_12_ = v___x_20_;
goto v___jp_11_;
}
else
{
v___y_12_ = v_v_7_;
goto v___jp_11_;
}
v___jp_11_:
{
size_t v___x_13_; size_t v___x_14_; lean_object* v___x_15_; 
v___x_13_ = ((size_t)1ULL);
v___x_14_ = lean_usize_add(v_i_4_, v___x_13_);
v___x_15_ = lean_array_uset(v_bs_x27_10_, v_i_4_, v___y_12_);
v_i_4_ = v___x_14_;
v_bs_5_ = v___x_15_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0___redArg___boxed(lean_object* v_val_21_, lean_object* v_i_22_, lean_object* v_sz_23_, lean_object* v_i_24_, lean_object* v_bs_25_){
_start:
{
size_t v_sz_boxed_26_; size_t v_i_boxed_27_; lean_object* v_res_28_; 
v_sz_boxed_26_ = lean_unbox_usize(v_sz_23_);
lean_dec(v_sz_23_);
v_i_boxed_27_ = lean_unbox_usize(v_i_24_);
lean_dec(v_i_24_);
v_res_28_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0___redArg(v_val_21_, v_i_22_, v_sz_boxed_26_, v_i_boxed_27_, v_bs_25_);
lean_dec(v_i_22_);
lean_dec_ref(v_val_21_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f(lean_object* v_env_29_, lean_object* v_decl_30_, lean_object* v_i_31_){
_start:
{
if (lean_ptr_tag(v_decl_30_) == 0)
{
lean_object* v_decl_32_; lean_object* v_value_33_; 
v_decl_32_ = lean_ctor_get(v_decl_30_, 0);
lean_inc_ref(v_decl_32_);
lean_dec_ref_known(v_decl_30_, 1);
v_value_33_ = lean_ctor_get(v_decl_32_, 3);
lean_inc(v_value_33_);
if (lean_obj_tag(v_value_33_) == 3)
{
lean_object* v_fvarId_34_; lean_object* v_binderName_35_; lean_object* v_type_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_69_; 
v_fvarId_34_ = lean_ctor_get(v_decl_32_, 0);
v_binderName_35_ = lean_ctor_get(v_decl_32_, 1);
v_type_36_ = lean_ctor_get(v_decl_32_, 2);
v_isSharedCheck_69_ = !lean_is_exclusive(v_decl_32_);
if (v_isSharedCheck_69_ == 0)
{
lean_object* v_unused_70_; 
v_unused_70_ = lean_ctor_get(v_decl_32_, 3);
lean_dec(v_unused_70_);
v___x_38_ = v_decl_32_;
v_isShared_39_ = v_isSharedCheck_69_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_type_36_);
lean_inc(v_binderName_35_);
lean_inc(v_fvarId_34_);
lean_dec(v_decl_32_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_69_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
lean_object* v_declName_40_; lean_object* v_us_41_; lean_object* v_args_42_; lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_68_; 
v_declName_40_ = lean_ctor_get(v_value_33_, 0);
v_us_41_ = lean_ctor_get(v_value_33_, 1);
v_args_42_ = lean_ctor_get(v_value_33_, 2);
v_isSharedCheck_68_ = !lean_is_exclusive(v_value_33_);
if (v_isSharedCheck_68_ == 0)
{
v___x_44_ = v_value_33_;
v_isShared_45_ = v_isSharedCheck_68_;
goto v_resetjp_43_;
}
else
{
lean_inc(v_args_42_);
lean_inc(v_us_41_);
lean_inc(v_declName_40_);
lean_dec(v_value_33_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_68_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
uint8_t v___x_46_; lean_object* v___x_47_; 
v___x_46_ = 0;
v___x_47_ = l_Lean_Environment_find_x3f(v_env_29_, v_declName_40_, v___x_46_);
if (lean_obj_tag(v___x_47_) == 1)
{
lean_object* v_val_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_66_; 
v_val_48_ = lean_ctor_get(v___x_47_, 0);
v_isSharedCheck_66_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_66_ == 0)
{
v___x_50_ = v___x_47_;
v_isShared_51_ = v_isSharedCheck_66_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_val_48_);
lean_dec(v___x_47_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_66_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
if (lean_obj_tag(v_val_48_) == 6)
{
lean_object* v_val_52_; size_t v_sz_53_; size_t v___x_54_; lean_object* v_args_55_; lean_object* v___x_57_; 
v_val_52_ = lean_ctor_get(v_val_48_, 0);
lean_inc_ref(v_val_52_);
lean_dec_ref_known(v_val_48_, 1);
v_sz_53_ = lean_array_size(v_args_42_);
v___x_54_ = ((size_t)0ULL);
v_args_55_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0___redArg(v_val_52_, v_i_31_, v_sz_53_, v___x_54_, v_args_42_);
lean_dec_ref(v_val_52_);
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 2, v_args_55_);
v___x_57_ = v___x_44_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_64_; 
v_reuseFailAlloc_64_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_64_, 0, v_declName_40_);
lean_ctor_set(v_reuseFailAlloc_64_, 1, v_us_41_);
lean_ctor_set(v_reuseFailAlloc_64_, 2, v_args_55_);
v___x_57_ = v_reuseFailAlloc_64_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
lean_object* v___x_59_; 
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 3, v___x_57_);
v___x_59_ = v___x_38_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v_fvarId_34_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_binderName_35_);
lean_ctor_set(v_reuseFailAlloc_63_, 2, v_type_36_);
lean_ctor_set(v_reuseFailAlloc_63_, 3, v___x_57_);
v___x_59_ = v_reuseFailAlloc_63_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
lean_object* v___x_61_; 
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 0, v___x_59_);
v___x_61_ = v___x_50_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v___x_59_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
return v___x_61_;
}
}
}
}
else
{
lean_object* v___x_65_; 
lean_del_object(v___x_50_);
lean_dec(v_val_48_);
lean_del_object(v___x_44_);
lean_dec_ref(v_args_42_);
lean_dec(v_us_41_);
lean_dec(v_declName_40_);
lean_del_object(v___x_38_);
lean_dec_ref(v_type_36_);
lean_dec(v_binderName_35_);
lean_dec(v_fvarId_34_);
v___x_65_ = lean_box(0);
return v___x_65_;
}
}
}
else
{
lean_object* v___x_67_; 
lean_dec(v___x_47_);
lean_del_object(v___x_44_);
lean_dec_ref(v_args_42_);
lean_dec(v_us_41_);
lean_dec(v_declName_40_);
lean_del_object(v___x_38_);
lean_dec_ref(v_type_36_);
lean_dec(v_binderName_35_);
lean_dec(v_fvarId_34_);
v___x_67_ = lean_box(0);
return v___x_67_;
}
}
}
}
else
{
lean_object* v___x_71_; 
lean_dec(v_value_33_);
lean_dec_ref(v_decl_32_);
v___x_71_ = lean_box(0);
return v___x_71_;
}
}
else
{
lean_object* v___x_72_; 
lean_dec_ref(v_decl_30_);
v___x_72_ = lean_box(0);
return v___x_72_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f___boxed(lean_object* v_env_73_, lean_object* v_decl_74_, lean_object* v_i_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f(v_env_73_, v_decl_74_, v_i_75_);
lean_dec(v_i_75_);
lean_dec_ref(v_env_73_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0(lean_object* v_val_77_, lean_object* v_i_78_, lean_object* v_as_79_, size_t v_sz_80_, size_t v_i_81_, lean_object* v_bs_82_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0___redArg(v_val_77_, v_i_78_, v_sz_80_, v_i_81_, v_bs_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0___boxed(lean_object* v_val_84_, lean_object* v_i_85_, lean_object* v_as_86_, lean_object* v_sz_87_, lean_object* v_i_88_, lean_object* v_bs_89_){
_start:
{
size_t v_sz_boxed_90_; size_t v_i_boxed_91_; lean_object* v_res_92_; 
v_sz_boxed_90_ = lean_unbox_usize(v_sz_87_);
lean_dec(v_sz_87_);
v_i_boxed_91_ = lean_unbox_usize(v_i_88_);
lean_dec(v_i_88_);
v_res_92_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f_spec__0(v_val_84_, v_i_85_, v_as_86_, v_sz_boxed_90_, v_i_boxed_91_, v_bs_89_);
lean_dec_ref(v_as_86_);
lean_dec(v_i_85_);
lean_dec_ref(v_val_84_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_splitCode(lean_object* v_code_93_, lean_object* v_decls_94_){
_start:
{
switch(lean_ptr_tag(v_code_93_))
{
case 0:
{
lean_object* v_decl_95_; lean_object* v_k_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v_decl_95_ = lean_ctor_get(v_code_93_, 0);
lean_inc_ref(v_decl_95_);
v_k_96_ = lean_ctor_get(v_code_93_, 1);
lean_inc_ref(v_k_96_);
lean_dec_ref_known(v_code_93_, 2);
v___x_97_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_97_, 0, v_decl_95_);
v___x_98_ = lean_array_push(v_decls_94_, v___x_97_);
v_code_93_ = v_k_96_;
v_decls_94_ = v___x_98_;
goto _start;
}
case 1:
{
lean_object* v_decl_100_; lean_object* v_k_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v_decl_100_ = lean_ctor_get(v_code_93_, 0);
lean_inc_ref(v_decl_100_);
v_k_101_ = lean_ctor_get(v_code_93_, 1);
lean_inc_ref(v_k_101_);
lean_dec_ref_known(v_code_93_, 2);
v___x_102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_102_, 0, v_decl_100_);
v___x_103_ = lean_array_push(v_decls_94_, v___x_102_);
v_code_93_ = v_k_101_;
v_decls_94_ = v___x_103_;
goto _start;
}
case 5:
{
lean_object* v_fvarId_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_113_; 
v_fvarId_105_ = lean_ctor_get(v_code_93_, 0);
v_isSharedCheck_113_ = !lean_is_exclusive(v_code_93_);
if (v_isSharedCheck_113_ == 0)
{
v___x_107_ = v_code_93_;
v_isShared_108_ = v_isSharedCheck_113_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_fvarId_105_);
lean_dec(v_code_93_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_113_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v___x_109_; lean_object* v___x_111_; 
v___x_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_109_, 0, v_decls_94_);
lean_ctor_set(v___x_109_, 1, v_fvarId_105_);
if (v_isShared_108_ == 0)
{
lean_ctor_set_tag(v___x_107_, 1);
lean_ctor_set(v___x_107_, 0, v___x_109_);
v___x_111_ = v___x_107_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v___x_109_);
v___x_111_ = v_reuseFailAlloc_112_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
return v___x_111_;
}
}
}
default: 
{
lean_object* v___x_114_; 
lean_dec_ref(v_decls_94_);
lean_dec_ref(v_code_93_);
v___x_114_ = lean_box(0);
return v___x_114_;
}
}
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__0___closed__0(void){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__0(lean_object* v_msg_116_){
_start:
{
lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_117_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__0___closed__0);
v___x_118_ = lean_panic_fn_borrowed(v___x_117_, v_msg_116_);
return v___x_118_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1___redArg(lean_object* v_a_119_, lean_object* v_x_120_){
_start:
{
if (!lean_is_scalar(v_x_120_))
{
lean_object* v_key_122_; lean_object* v_tail_123_; uint8_t v___x_124_; 
v_key_122_ = lean_ctor_get(v_x_120_, 0);
v_tail_123_ = lean_ctor_get(v_x_120_, 2);
v___x_124_ = l_Lean_instBEqFVarId_beq(v_key_122_, v_a_119_);
if (v___x_124_ == 0)
{
v_x_120_ = v_tail_123_;
goto _start;
}
else
{
return v___x_124_;
}
}
else
{
uint8_t v___x_121_; 
v___x_121_ = 0;
return v___x_121_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1___redArg___boxed(lean_object* v_a_126_, lean_object* v_x_127_){
_start:
{
uint8_t v_res_128_; lean_object* v_r_129_; 
v_res_128_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1___redArg(v_a_126_, v_x_127_);
lean_dec(v_x_127_);
lean_dec(v_a_126_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1___redArg(lean_object* v_m_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_buckets_132_; lean_object* v___x_133_; uint64_t v___x_134_; uint64_t v___x_135_; uint64_t v___x_136_; uint64_t v_fold_137_; uint64_t v___x_138_; uint64_t v___x_139_; uint64_t v___x_140_; size_t v___x_141_; size_t v___x_142_; size_t v___x_143_; size_t v___x_144_; size_t v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v_buckets_132_ = lean_ctor_get(v_m_130_, 1);
v___x_133_ = lean_array_get_size(v_buckets_132_);
v___x_134_ = l_Lean_instHashableFVarId_hash(v_a_131_);
v___x_135_ = 32ULL;
v___x_136_ = lean_uint64_shift_right(v___x_134_, v___x_135_);
v_fold_137_ = lean_uint64_xor(v___x_134_, v___x_136_);
v___x_138_ = 16ULL;
v___x_139_ = lean_uint64_shift_right(v_fold_137_, v___x_138_);
v___x_140_ = lean_uint64_xor(v_fold_137_, v___x_139_);
v___x_141_ = lean_uint64_to_usize(v___x_140_);
v___x_142_ = lean_usize_of_nat(v___x_133_);
v___x_143_ = ((size_t)1ULL);
v___x_144_ = lean_usize_sub(v___x_142_, v___x_143_);
v___x_145_ = lean_usize_land(v___x_141_, v___x_144_);
v___x_146_ = lean_array_uget_borrowed(v_buckets_132_, v___x_145_);
v___x_147_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1___redArg(v_a_131_, v___x_146_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1___redArg___boxed(lean_object* v_m_148_, lean_object* v_a_149_){
_start:
{
uint8_t v_res_150_; lean_object* v_r_151_; 
v_res_150_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1___redArg(v_m_148_, v_a_149_);
lean_dec(v_a_149_);
lean_dec_ref(v_m_148_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__3(void){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_155_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__2));
v___x_156_ = lean_unsigned_to_nat(20u);
v___x_157_ = lean_unsigned_to_nat(115u);
v___x_158_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__1));
v___x_159_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__0));
v___x_160_ = l_mkPanicMessageWithDecl(v___x_159_, v___x_158_, v___x_157_, v___x_156_, v___x_155_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2(lean_object* v_env_161_, lean_object* v_snd_162_, lean_object* v_code_163_, lean_object* v_as_164_, size_t v_sz_165_, size_t v_i_166_, lean_object* v_b_167_){
_start:
{
lean_object* v_a_169_; uint8_t v___x_173_; 
v___x_173_ = lean_usize_dec_lt(v_i_166_, v_sz_165_);
if (v___x_173_ == 0)
{
lean_dec_ref(v_code_163_);
return v_b_167_;
}
else
{
lean_object* v_snd_174_; lean_object* v___x_176_; uint8_t v_isShared_177_; uint8_t v_isSharedCheck_243_; 
v_snd_174_ = lean_ctor_get(v_b_167_, 1);
v_isSharedCheck_243_ = !lean_is_exclusive(v_b_167_);
if (v_isSharedCheck_243_ == 0)
{
lean_object* v_unused_244_; 
v_unused_244_ = lean_ctor_get(v_b_167_, 0);
lean_dec(v_unused_244_);
v___x_176_ = v_b_167_;
v_isShared_177_ = v_isSharedCheck_243_;
goto v_resetjp_175_;
}
else
{
lean_inc(v_snd_174_);
lean_dec(v_b_167_);
v___x_176_ = lean_box(0);
v_isShared_177_ = v_isSharedCheck_243_;
goto v_resetjp_175_;
}
v_resetjp_175_:
{
lean_object* v_snd_178_; lean_object* v_fst_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_242_; 
v_snd_178_ = lean_ctor_get(v_snd_174_, 1);
v_fst_179_ = lean_ctor_get(v_snd_174_, 0);
v_isSharedCheck_242_ = !lean_is_exclusive(v_snd_174_);
if (v_isSharedCheck_242_ == 0)
{
v___x_181_ = v_snd_174_;
v_isShared_182_ = v_isSharedCheck_242_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_snd_178_);
lean_inc(v_fst_179_);
lean_dec(v_snd_174_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_242_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v_fst_183_; lean_object* v_snd_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_241_; 
v_fst_183_ = lean_ctor_get(v_snd_178_, 0);
v_snd_184_ = lean_ctor_get(v_snd_178_, 1);
v_isSharedCheck_241_ = !lean_is_exclusive(v_snd_178_);
if (v_isSharedCheck_241_ == 0)
{
v___x_186_ = v_snd_178_;
v_isShared_187_ = v_isSharedCheck_241_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_snd_184_);
lean_inc(v_fst_183_);
lean_dec(v_snd_178_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_241_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_188_; lean_object* v___y_190_; lean_object* v___y_191_; lean_object* v___y_192_; lean_object* v_a_202_; lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_188_ = lean_box(0);
v_a_202_ = lean_array_uget_borrowed(v_as_164_, v_i_166_);
v___x_203_ = l_Lean_Compiler_LCNF_CodeDecl_fvarId(v_a_202_);
v___x_204_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1___redArg(v_fst_183_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
lean_dec(v___x_203_);
lean_del_object(v___x_186_);
lean_del_object(v___x_181_);
lean_del_object(v___x_176_);
v___x_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_205_, 0, v_fst_183_);
lean_ctor_set(v___x_205_, 1, v_snd_184_);
v___x_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_206_, 0, v_fst_179_);
lean_ctor_set(v___x_206_, 1, v___x_205_);
v___x_207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_207_, 0, v___x_188_);
lean_ctor_set(v___x_207_, 1, v___x_206_);
v_a_169_ = v___x_207_;
goto v___jp_168_;
}
else
{
uint8_t v___x_208_; lean_object* v_projs_210_; lean_object* v_decl_211_; lean_object* v_decl_212_; lean_object* v_projs_216_; lean_object* v_decl_217_; 
v___x_208_ = 0;
if (lean_obj_tag(v_snd_184_) == 1)
{
lean_object* v_head_224_; lean_object* v_tail_225_; lean_object* v___x_226_; 
v_head_224_ = lean_ctor_get(v_snd_184_, 0);
v_tail_225_ = lean_ctor_get(v_snd_184_, 1);
lean_inc(v_a_202_);
v___x_226_ = l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCtor_x3f(v_env_161_, v_a_202_, v_head_224_);
if (lean_obj_tag(v___x_226_) == 1)
{
lean_object* v_val_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_234_; 
lean_inc(v_tail_225_);
lean_dec_ref_known(v_snd_184_, 2);
lean_dec(v___x_203_);
v_val_227_ = lean_ctor_get(v___x_226_, 0);
v_isSharedCheck_234_ = !lean_is_exclusive(v___x_226_);
if (v_isSharedCheck_234_ == 0)
{
v___x_229_ = v___x_226_;
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_val_227_);
lean_dec(v___x_226_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_232_; 
lean_inc(v_val_227_);
if (v_isShared_230_ == 0)
{
lean_ctor_set_tag(v___x_229_, 0);
v___x_232_ = v___x_229_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_val_227_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
v_projs_210_ = v_tail_225_;
v_decl_211_ = v___x_232_;
v_decl_212_ = v_val_227_;
goto v___jp_209_;
}
}
}
else
{
uint8_t v___x_235_; 
lean_dec(v___x_226_);
v___x_235_ = l_Lean_instBEqFVarId_beq(v___x_203_, v_snd_162_);
lean_dec(v___x_203_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; 
lean_dec_ref_known(v_snd_184_, 2);
v___x_236_ = lean_box(0);
lean_inc(v_a_202_);
v_projs_216_ = v___x_236_;
v_decl_217_ = v_a_202_;
goto v___jp_215_;
}
else
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
lean_del_object(v___x_186_);
lean_del_object(v___x_181_);
lean_del_object(v___x_176_);
v___x_237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_237_, 0, v_code_163_);
v___x_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_238_, 0, v_fst_183_);
lean_ctor_set(v___x_238_, 1, v_snd_184_);
v___x_239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_239_, 0, v_fst_179_);
lean_ctor_set(v___x_239_, 1, v___x_238_);
v___x_240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_240_, 0, v___x_237_);
lean_ctor_set(v___x_240_, 1, v___x_239_);
return v___x_240_;
}
}
}
else
{
lean_dec(v___x_203_);
lean_inc(v_a_202_);
v_projs_216_ = v_snd_184_;
v_decl_217_ = v_a_202_;
goto v___jp_215_;
}
v___jp_209_:
{
lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_213_ = l_Lean_Compiler_LCNF_CodeDecl_collectUsed(v___x_208_, v_decl_211_, v_fst_183_);
v___x_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_214_, 0, v_decl_212_);
lean_ctor_set(v___x_214_, 1, v_fst_179_);
v___y_190_ = v___x_213_;
v___y_191_ = v_projs_210_;
v___y_192_ = v___x_214_;
goto v___jp_189_;
}
v___jp_215_:
{
lean_object* v___x_218_; 
lean_inc(v_fst_183_);
lean_inc_ref(v_decl_217_);
v___x_218_ = l_Lean_Compiler_LCNF_CodeDecl_collectUsed(v___x_208_, v_decl_217_, v_fst_183_);
switch(lean_ptr_tag(v_decl_217_))
{
case 0:
{
lean_object* v_decl_219_; 
lean_dec_ref(v___x_218_);
v_decl_219_ = lean_ctor_get(v_decl_217_, 0);
lean_inc_ref(v_decl_219_);
v_projs_210_ = v_projs_216_;
v_decl_211_ = v_decl_217_;
v_decl_212_ = v_decl_219_;
goto v___jp_209_;
}
case 1:
{
lean_object* v_decl_220_; lean_object* v___x_221_; 
lean_dec(v_fst_183_);
v_decl_220_ = lean_ctor_get(v_decl_217_, 0);
lean_inc_ref(v_decl_220_);
lean_dec_ref_known(v_decl_217_, 1);
v___x_221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_221_, 0, v_decl_220_);
lean_ctor_set(v___x_221_, 1, v_fst_179_);
v___y_190_ = v___x_218_;
v___y_191_ = v_projs_216_;
v___y_192_ = v___x_221_;
goto v___jp_189_;
}
case 2:
{
lean_object* v___x_222_; lean_object* v___x_223_; 
lean_dec_ref_known(v_decl_217_, 1);
lean_dec(v_fst_183_);
lean_dec(v_fst_179_);
v___x_222_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__3);
v___x_223_ = l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__0(v___x_222_);
v___y_190_ = v___x_218_;
v___y_191_ = v_projs_216_;
v___y_192_ = v___x_223_;
goto v___jp_189_;
}
default: LEAN_UNREACHABLE();
}
}
}
v___jp_189_:
{
lean_object* v___x_194_; 
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 1, v___y_191_);
lean_ctor_set(v___x_186_, 0, v___y_190_);
v___x_194_ = v___x_186_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v___y_190_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v___y_191_);
v___x_194_ = v_reuseFailAlloc_201_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
lean_object* v___x_196_; 
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 1, v___x_194_);
lean_ctor_set(v___x_181_, 0, v___y_192_);
v___x_196_ = v___x_181_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v___y_192_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v___x_194_);
v___x_196_ = v_reuseFailAlloc_200_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_object* v___x_198_; 
if (v_isShared_177_ == 0)
{
lean_ctor_set(v___x_176_, 1, v___x_196_);
lean_ctor_set(v___x_176_, 0, v___x_188_);
v___x_198_ = v___x_176_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v___x_196_);
v___x_198_ = v_reuseFailAlloc_199_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
v_a_169_ = v___x_198_;
goto v___jp_168_;
}
}
}
}
}
}
}
}
v___jp_168_:
{
size_t v___x_170_; size_t v___x_171_; 
v___x_170_ = ((size_t)1ULL);
v___x_171_ = lean_usize_add(v_i_166_, v___x_170_);
v_i_166_ = v___x_171_;
v_b_167_ = v_a_169_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___boxed(lean_object* v_env_245_, lean_object* v_snd_246_, lean_object* v_code_247_, lean_object* v_as_248_, lean_object* v_sz_249_, lean_object* v_i_250_, lean_object* v_b_251_){
_start:
{
size_t v_sz_boxed_252_; size_t v_i_boxed_253_; lean_object* v_res_254_; 
v_sz_boxed_252_ = lean_unbox_usize(v_sz_249_);
lean_dec(v_sz_249_);
v_i_boxed_253_ = lean_unbox_usize(v_i_250_);
lean_dec(v_i_250_);
v_res_254_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2(v_env_245_, v_snd_246_, v_code_247_, v_as_248_, v_sz_boxed_252_, v_i_boxed_253_, v_b_251_);
lean_dec_ref(v_as_248_);
lean_dec(v_snd_246_);
lean_dec_ref(v_env_245_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode(lean_object* v_env_257_, lean_object* v_code_258_, lean_object* v_projs_259_){
_start:
{
lean_object* v___x_260_; lean_object* v___x_261_; 
v___x_260_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode___closed__0));
lean_inc_ref(v_code_258_);
v___x_261_ = l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_splitCode(v_code_258_, v___x_260_);
if (lean_obj_tag(v___x_261_) == 1)
{
lean_object* v_val_262_; lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_292_; 
v_val_262_ = lean_ctor_get(v___x_261_, 0);
v_isSharedCheck_292_ = !lean_is_exclusive(v___x_261_);
if (v_isSharedCheck_292_ == 0)
{
v___x_264_ = v___x_261_;
v_isShared_265_ = v_isSharedCheck_292_;
goto v_resetjp_263_;
}
else
{
lean_inc(v_val_262_);
lean_dec(v___x_261_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_292_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
lean_object* v_fst_266_; lean_object* v_snd_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_291_; 
v_fst_266_ = lean_ctor_get(v_val_262_, 0);
v_snd_267_ = lean_ctor_get(v_val_262_, 1);
v_isSharedCheck_291_ = !lean_is_exclusive(v_val_262_);
if (v_isSharedCheck_291_ == 0)
{
v___x_269_ = v_val_262_;
v_isShared_270_ = v_isSharedCheck_291_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_snd_267_);
lean_inc(v_fst_266_);
lean_dec(v_val_262_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_291_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_271_; uint8_t v___x_272_; lean_object* v_result_274_; 
v___x_271_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v___x_272_ = 0;
lean_inc(v_snd_267_);
if (v_isShared_265_ == 0)
{
lean_ctor_set_tag(v___x_264_, 5);
lean_ctor_set(v___x_264_, 0, v_snd_267_);
v_result_274_ = v___x_264_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v_snd_267_);
v_result_274_ = v_reuseFailAlloc_290_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
lean_object* v_used_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_279_; 
lean_inc_ref(v_result_274_);
v_used_275_ = l_Lean_Compiler_LCNF_Code_collectUsed(v___x_272_, v_result_274_, v___x_271_);
v___x_276_ = l_Array_reverse___redArg(v_fst_266_);
v___x_277_ = lean_box(0);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 1, v_projs_259_);
lean_ctor_set(v___x_269_, 0, v_used_275_);
v___x_279_ = v___x_269_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v_used_275_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v_projs_259_);
v___x_279_ = v_reuseFailAlloc_289_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
lean_object* v___x_280_; lean_object* v___x_281_; size_t v_sz_282_; size_t v___x_283_; lean_object* v___x_284_; lean_object* v_fst_285_; 
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v_result_274_);
lean_ctor_set(v___x_280_, 1, v___x_279_);
v___x_281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_281_, 0, v___x_277_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
v_sz_282_ = lean_array_size(v___x_276_);
v___x_283_ = ((size_t)0ULL);
v___x_284_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2(v_env_257_, v_snd_267_, v_code_258_, v___x_276_, v_sz_282_, v___x_283_, v___x_281_);
lean_dec_ref(v___x_276_);
lean_dec(v_snd_267_);
v_fst_285_ = lean_ctor_get(v___x_284_, 0);
if (!lean_is_scalar(v_fst_285_))
{
lean_object* v_val_288_; 
lean_inc_ref(v_fst_285_);
lean_dec_ref(v___x_284_);
v_val_288_ = lean_ctor_get(v_fst_285_, 0);
lean_inc(v_val_288_);
lean_dec_ref_known(v_fst_285_, 1);
return v_val_288_;
}
else
{
lean_object* v_snd_286_; lean_object* v_fst_287_; 
v_snd_286_ = lean_ctor_get(v___x_284_, 1);
lean_inc(v_snd_286_);
lean_dec_ref(v___x_284_);
v_fst_287_ = lean_ctor_get(v_snd_286_, 0);
lean_inc(v_fst_287_);
lean_dec(v_snd_286_);
return v_fst_287_;
}
}
}
}
}
}
else
{
lean_dec(v___x_261_);
lean_dec(v_projs_259_);
return v_code_258_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode___boxed(lean_object* v_env_293_, lean_object* v_code_294_, lean_object* v_projs_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode(v_env_293_, v_code_294_, v_projs_295_);
lean_dec_ref(v_env_293_);
return v_res_296_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1(lean_object* v_00_u03b2_297_, lean_object* v_m_298_, lean_object* v_a_299_){
_start:
{
uint8_t v___x_300_; 
v___x_300_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1___redArg(v_m_298_, v_a_299_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1___boxed(lean_object* v_00_u03b2_301_, lean_object* v_m_302_, lean_object* v_a_303_){
_start:
{
uint8_t v_res_304_; lean_object* v_r_305_; 
v_res_304_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1(v_00_u03b2_301_, v_m_302_, v_a_303_);
lean_dec(v_a_303_);
lean_dec_ref(v_m_302_);
v_r_305_ = lean_box(v_res_304_);
return v_r_305_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1(lean_object* v_00_u03b2_306_, lean_object* v_a_307_, lean_object* v_x_308_){
_start:
{
uint8_t v___x_309_; 
v___x_309_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1___redArg(v_a_307_, v_x_308_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1___boxed(lean_object* v_00_u03b2_310_, lean_object* v_a_311_, lean_object* v_x_312_){
_start:
{
uint8_t v_res_313_; lean_object* v_r_314_; 
v_res_313_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__1_spec__1(v_00_u03b2_310_, v_a_311_, v_x_312_);
lean_dec(v_x_312_);
lean_dec(v_a_311_);
v_r_314_ = lean_box(v_res_313_);
return v_r_314_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__0(void){
_start:
{
lean_object* v___x_315_; 
v___x_315_ = l_instMonadEIO___redArg();
return v___x_315_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0(lean_object* v_msg_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v_toApplicative_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_428_; 
v___x_332_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__0);
v___x_333_ = l_StateRefT_x27_instMonad___redArg(v___x_332_);
v_toApplicative_334_ = lean_ctor_get(v___x_333_, 0);
v_isSharedCheck_428_ = !lean_is_exclusive(v___x_333_);
if (v_isSharedCheck_428_ == 0)
{
lean_object* v_unused_429_; 
v_unused_429_ = lean_ctor_get(v___x_333_, 1);
lean_dec(v_unused_429_);
v___x_336_ = v___x_333_;
v_isShared_337_ = v_isSharedCheck_428_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_toApplicative_334_);
lean_dec(v___x_333_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_428_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v_toFunctor_338_; lean_object* v_toSeq_339_; lean_object* v_toSeqLeft_340_; lean_object* v_toSeqRight_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_426_; 
v_toFunctor_338_ = lean_ctor_get(v_toApplicative_334_, 0);
v_toSeq_339_ = lean_ctor_get(v_toApplicative_334_, 2);
v_toSeqLeft_340_ = lean_ctor_get(v_toApplicative_334_, 3);
v_toSeqRight_341_ = lean_ctor_get(v_toApplicative_334_, 4);
v_isSharedCheck_426_ = !lean_is_exclusive(v_toApplicative_334_);
if (v_isSharedCheck_426_ == 0)
{
lean_object* v_unused_427_; 
v_unused_427_ = lean_ctor_get(v_toApplicative_334_, 1);
lean_dec(v_unused_427_);
v___x_343_ = v_toApplicative_334_;
v_isShared_344_ = v_isSharedCheck_426_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_toSeqRight_341_);
lean_inc(v_toSeqLeft_340_);
lean_inc(v_toSeq_339_);
lean_inc(v_toFunctor_338_);
lean_dec(v_toApplicative_334_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_426_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___f_345_; lean_object* v___f_346_; lean_object* v___f_347_; lean_object* v___f_348_; lean_object* v___x_349_; lean_object* v___f_350_; lean_object* v___f_351_; lean_object* v___f_352_; lean_object* v___x_354_; 
v___f_345_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__1));
v___f_346_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__2));
lean_inc_ref(v_toFunctor_338_);
v___f_347_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_347_, 0, v_toFunctor_338_);
v___f_348_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_348_, 0, v_toFunctor_338_);
v___x_349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_349_, 0, v___f_347_);
lean_ctor_set(v___x_349_, 1, v___f_348_);
v___f_350_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_350_, 0, v_toSeqRight_341_);
v___f_351_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_351_, 0, v_toSeqLeft_340_);
v___f_352_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_352_, 0, v_toSeq_339_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 4, v___f_350_);
lean_ctor_set(v___x_343_, 3, v___f_351_);
lean_ctor_set(v___x_343_, 2, v___f_352_);
lean_ctor_set(v___x_343_, 1, v___f_345_);
lean_ctor_set(v___x_343_, 0, v___x_349_);
v___x_354_ = v___x_343_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_349_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v___f_345_);
lean_ctor_set(v_reuseFailAlloc_425_, 2, v___f_352_);
lean_ctor_set(v_reuseFailAlloc_425_, 3, v___f_351_);
lean_ctor_set(v_reuseFailAlloc_425_, 4, v___f_350_);
v___x_354_ = v_reuseFailAlloc_425_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
lean_object* v___x_356_; 
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 1, v___f_346_);
lean_ctor_set(v___x_336_, 0, v___x_354_);
v___x_356_ = v___x_336_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_354_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v___f_346_);
v___x_356_ = v_reuseFailAlloc_424_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
lean_object* v___x_357_; lean_object* v_toApplicative_358_; lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_422_; 
v___x_357_ = l_StateRefT_x27_instMonad___redArg(v___x_356_);
v_toApplicative_358_ = lean_ctor_get(v___x_357_, 0);
v_isSharedCheck_422_ = !lean_is_exclusive(v___x_357_);
if (v_isSharedCheck_422_ == 0)
{
lean_object* v_unused_423_; 
v_unused_423_ = lean_ctor_get(v___x_357_, 1);
lean_dec(v_unused_423_);
v___x_360_ = v___x_357_;
v_isShared_361_ = v_isSharedCheck_422_;
goto v_resetjp_359_;
}
else
{
lean_inc(v_toApplicative_358_);
lean_dec(v___x_357_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_422_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
lean_object* v_toFunctor_362_; lean_object* v_toSeq_363_; lean_object* v_toSeqLeft_364_; lean_object* v_toSeqRight_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_420_; 
v_toFunctor_362_ = lean_ctor_get(v_toApplicative_358_, 0);
v_toSeq_363_ = lean_ctor_get(v_toApplicative_358_, 2);
v_toSeqLeft_364_ = lean_ctor_get(v_toApplicative_358_, 3);
v_toSeqRight_365_ = lean_ctor_get(v_toApplicative_358_, 4);
v_isSharedCheck_420_ = !lean_is_exclusive(v_toApplicative_358_);
if (v_isSharedCheck_420_ == 0)
{
lean_object* v_unused_421_; 
v_unused_421_ = lean_ctor_get(v_toApplicative_358_, 1);
lean_dec(v_unused_421_);
v___x_367_ = v_toApplicative_358_;
v_isShared_368_ = v_isSharedCheck_420_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_toSeqRight_365_);
lean_inc(v_toSeqLeft_364_);
lean_inc(v_toSeq_363_);
lean_inc(v_toFunctor_362_);
lean_dec(v_toApplicative_358_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_420_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___f_369_; lean_object* v___f_370_; lean_object* v___f_371_; lean_object* v___f_372_; lean_object* v___x_373_; lean_object* v___f_374_; lean_object* v___f_375_; lean_object* v___f_376_; lean_object* v___x_378_; 
v___f_369_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__3));
v___f_370_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__4));
lean_inc_ref(v_toFunctor_362_);
v___f_371_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_371_, 0, v_toFunctor_362_);
v___f_372_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_372_, 0, v_toFunctor_362_);
v___x_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_373_, 0, v___f_371_);
lean_ctor_set(v___x_373_, 1, v___f_372_);
v___f_374_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_374_, 0, v_toSeqRight_365_);
v___f_375_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_375_, 0, v_toSeqLeft_364_);
v___f_376_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_376_, 0, v_toSeq_363_);
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 4, v___f_374_);
lean_ctor_set(v___x_367_, 3, v___f_375_);
lean_ctor_set(v___x_367_, 2, v___f_376_);
lean_ctor_set(v___x_367_, 1, v___f_369_);
lean_ctor_set(v___x_367_, 0, v___x_373_);
v___x_378_ = v___x_367_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v___x_373_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v___f_369_);
lean_ctor_set(v_reuseFailAlloc_419_, 2, v___f_376_);
lean_ctor_set(v_reuseFailAlloc_419_, 3, v___f_375_);
lean_ctor_set(v_reuseFailAlloc_419_, 4, v___f_374_);
v___x_378_ = v_reuseFailAlloc_419_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_380_; 
if (v_isShared_361_ == 0)
{
lean_ctor_set(v___x_360_, 1, v___f_370_);
lean_ctor_set(v___x_360_, 0, v___x_378_);
v___x_380_ = v___x_360_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_378_);
lean_ctor_set(v_reuseFailAlloc_418_, 1, v___f_370_);
v___x_380_ = v_reuseFailAlloc_418_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v_toApplicative_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_416_; 
v___x_381_ = l_ReaderT_instMonad___redArg(v___x_380_);
v___x_382_ = l_StateRefT_x27_instMonad___redArg(v___x_381_);
v_toApplicative_383_ = lean_ctor_get(v___x_382_, 0);
v_isSharedCheck_416_ = !lean_is_exclusive(v___x_382_);
if (v_isSharedCheck_416_ == 0)
{
lean_object* v_unused_417_; 
v_unused_417_ = lean_ctor_get(v___x_382_, 1);
lean_dec(v_unused_417_);
v___x_385_ = v___x_382_;
v_isShared_386_ = v_isSharedCheck_416_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_toApplicative_383_);
lean_dec(v___x_382_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_416_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v_toFunctor_387_; lean_object* v_toSeq_388_; lean_object* v_toSeqLeft_389_; lean_object* v_toSeqRight_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_414_; 
v_toFunctor_387_ = lean_ctor_get(v_toApplicative_383_, 0);
v_toSeq_388_ = lean_ctor_get(v_toApplicative_383_, 2);
v_toSeqLeft_389_ = lean_ctor_get(v_toApplicative_383_, 3);
v_toSeqRight_390_ = lean_ctor_get(v_toApplicative_383_, 4);
v_isSharedCheck_414_ = !lean_is_exclusive(v_toApplicative_383_);
if (v_isSharedCheck_414_ == 0)
{
lean_object* v_unused_415_; 
v_unused_415_ = lean_ctor_get(v_toApplicative_383_, 1);
lean_dec(v_unused_415_);
v___x_392_ = v_toApplicative_383_;
v_isShared_393_ = v_isSharedCheck_414_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_toSeqRight_390_);
lean_inc(v_toSeqLeft_389_);
lean_inc(v_toSeq_388_);
lean_inc(v_toFunctor_387_);
lean_dec(v_toApplicative_383_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_414_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___f_394_; lean_object* v___f_395_; lean_object* v___f_396_; lean_object* v___f_397_; lean_object* v___x_398_; lean_object* v___f_399_; lean_object* v___f_400_; lean_object* v___f_401_; lean_object* v___x_403_; 
v___f_394_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__5));
v___f_395_ = ((lean_object*)(l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___closed__6));
lean_inc_ref(v_toFunctor_387_);
v___f_396_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_396_, 0, v_toFunctor_387_);
v___f_397_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_397_, 0, v_toFunctor_387_);
v___x_398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_398_, 0, v___f_396_);
lean_ctor_set(v___x_398_, 1, v___f_397_);
v___f_399_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_399_, 0, v_toSeqRight_390_);
v___f_400_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_400_, 0, v_toSeqLeft_389_);
v___f_401_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_401_, 0, v_toSeq_388_);
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 4, v___f_399_);
lean_ctor_set(v___x_392_, 3, v___f_400_);
lean_ctor_set(v___x_392_, 2, v___f_401_);
lean_ctor_set(v___x_392_, 1, v___f_394_);
lean_ctor_set(v___x_392_, 0, v___x_398_);
v___x_403_ = v___x_392_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_413_, 1, v___f_394_);
lean_ctor_set(v_reuseFailAlloc_413_, 2, v___f_401_);
lean_ctor_set(v_reuseFailAlloc_413_, 3, v___f_400_);
lean_ctor_set(v_reuseFailAlloc_413_, 4, v___f_399_);
v___x_403_ = v_reuseFailAlloc_413_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
lean_object* v___x_405_; 
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 1, v___f_395_);
lean_ctor_set(v___x_385_, 0, v___x_403_);
v___x_405_ = v___x_385_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_403_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v___f_395_);
v___x_405_ = v_reuseFailAlloc_412_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_406_; lean_object* v_toApplicative_407_; lean_object* v_toPure_408_; lean_object* v___x_409_; lean_object* v___x_21350__overap_410_; lean_object* v___x_411_; 
v___x_406_ = l_StateRefT_x27_instMonad___redArg(v___x_405_);
v_toApplicative_407_ = lean_ctor_get(v___x_406_, 0);
lean_inc_ref(v_toApplicative_407_);
lean_dec_ref(v___x_406_);
v_toPure_408_ = lean_ctor_get(v_toApplicative_407_, 1);
lean_inc(v_toPure_408_);
lean_dec_ref(v_toApplicative_407_);
v___x_409_ = l_OptionT_instInhabitedOfPure___redArg(v_toPure_408_);
v___x_21350__overap_410_ = lean_panic_fn_borrowed(v___x_409_, v_msg_322_);
lean_dec(v___x_409_);
lean_inc(v___y_330_);
lean_inc_ref(v___y_329_);
lean_inc(v___y_328_);
lean_inc_ref(v___y_327_);
lean_inc_ref(v___y_326_);
lean_inc(v___y_325_);
lean_inc_ref(v___y_324_);
lean_inc(v___y_323_);
v___x_411_ = lean_apply_9(v___x_21350__overap_410_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_411_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_411_);
lean_dec_ref(v___x_411_);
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
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0___boxed(lean_object* v_msg_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_){
_start:
{
lean_object* v_res_440_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0(v_msg_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
v_res_440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_440_, 0, _res.v0);
}
lean_dec(v___y_438_);
lean_dec_ref(v___y_437_);
lean_dec(v___y_436_);
lean_dec_ref(v___y_435_);
lean_dec_ref(v___y_434_);
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
lean_dec(v___y_431_);
return v_res_440_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__1(void){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_442_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__2));
v___x_443_ = lean_unsigned_to_nat(34u);
v___x_444_ = lean_unsigned_to_nat(60u);
v___x_445_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__0));
v___x_446_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode_spec__2___closed__0));
v___x_447_ = l_mkPanicMessageWithDecl(v___x_446_, v___x_445_, v___x_444_, v___x_443_, v___x_442_);
return v___x_447_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit(lean_object* v_fvarId_448_, lean_object* v_projs_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_){
_start:
{
uint8_t v___x_465_; lean_object* v___x_466_; lean_object* v___y_467_; uint8_t v___y_468_; 
v___x_465_ = 0;
v___x_466_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v___x_465_, v_fvarId_448_, v_a_455_);
v___y_467_ = _res.v0;
v___y_468_ = _res.v1;
}
lean_dec(v_fvarId_448_);
if (v___y_468_ == 0)
{
if (lean_obj_tag(v___y_467_) == 1)
{
lean_object* v_val_469_; lean_object* v_value_470_; 
v_val_469_ = lean_ctor_get(v___y_467_, 0);
lean_inc(v_val_469_);
lean_dec_ref_known(v___y_467_, 1);
v_value_470_ = lean_ctor_get(v_val_469_, 3);
lean_inc(v_value_470_);
lean_dec(v_val_469_);
switch(lean_obj_tag(v_value_470_))
{
case 2:
{
lean_object* v_idx_471_; lean_object* v_struct_472_; lean_object* v___x_473_; 
v_idx_471_ = lean_ctor_get(v_value_470_, 1);
lean_inc(v_idx_471_);
v_struct_472_ = lean_ctor_get(v_value_470_, 2);
lean_inc(v_struct_472_);
lean_dec_ref_known(v_value_470_, 3);
v___x_473_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_473_, 0, v_idx_471_);
lean_ctor_set(v___x_473_, 1, v_projs_449_);
v_fvarId_448_ = v_struct_472_;
v_projs_449_ = v___x_473_;
goto _start;
}
case 3:
{
lean_object* v_declName_476_; lean_object* v_us_477_; lean_object* v_args_478_; lean_object* v___y_480_; lean_object* v___y_481_; lean_object* v___y_482_; lean_object* v___y_483_; lean_object* v___y_484_; lean_object* v___y_485_; lean_object* v___y_486_; lean_object* v___y_487_; lean_object* v___x_518_; lean_object* v_env_519_; uint8_t v___x_520_; lean_object* v___x_521_; 
v_declName_476_ = lean_ctor_get(v_value_470_, 0);
lean_inc(v_declName_476_);
v_us_477_ = lean_ctor_get(v_value_470_, 1);
lean_inc(v_us_477_);
v_args_478_ = lean_ctor_get(v_value_470_, 2);
lean_inc_ref(v_args_478_);
lean_dec_ref_known(v_value_470_, 3);
v___x_518_ = lean_st_ref_get(v_a_457_);
v_env_519_ = lean_ctor_get(v___x_518_, 0);
lean_inc_ref(v_env_519_);
lean_dec(v___x_518_);
v___x_520_ = 0;
v___x_521_ = l_Lean_Environment_find_x3f(v_env_519_, v_declName_476_, v___x_520_);
lean_dec_ref(v_env_519_);
if (lean_obj_tag(v___x_521_) == 1)
{
lean_object* v_val_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_567_; 
v_val_522_ = lean_ctor_get(v___x_521_, 0);
v_isSharedCheck_567_ = !lean_is_exclusive(v___x_521_);
if (v_isSharedCheck_567_ == 0)
{
v___x_524_ = v___x_521_;
v_isShared_525_ = v_isSharedCheck_567_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_val_522_);
lean_dec(v___x_521_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_567_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
if (lean_obj_tag(v_val_522_) == 6)
{
lean_dec(v_us_477_);
lean_dec(v_declName_476_);
if (lean_obj_tag(v_projs_449_) == 1)
{
lean_object* v_val_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_563_; 
v_val_526_ = lean_ctor_get(v_val_522_, 0);
v_isSharedCheck_563_ = !lean_is_exclusive(v_val_522_);
if (v_isSharedCheck_563_ == 0)
{
v___x_528_ = v_val_522_;
v_isShared_529_ = v_isSharedCheck_563_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_val_526_);
lean_dec(v_val_522_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_563_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v_head_530_; lean_object* v_tail_531_; lean_object* v_fvarId_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_536_; lean_object* v___y_537_; lean_object* v___y_538_; lean_object* v___y_539_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v_numParams_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v_head_530_ = lean_ctor_get(v_projs_449_, 0);
lean_inc(v_head_530_);
v_tail_531_ = lean_ctor_get(v_projs_449_, 1);
lean_inc(v_tail_531_);
lean_dec_ref_known(v_projs_449_, 2);
v_numParams_549_ = lean_ctor_get(v_val_526_, 3);
lean_inc(v_numParams_549_);
lean_dec_ref(v_val_526_);
v___x_550_ = lean_nat_add(v_numParams_549_, v_head_530_);
lean_dec(v_head_530_);
lean_dec(v_numParams_549_);
v___x_551_ = lean_array_get(v___x_466_, v_args_478_, v___x_550_);
lean_dec(v___x_550_);
lean_dec_ref(v_args_478_);
if (lean_obj_tag(v___x_551_) == 1)
{
lean_object* v_fvarId_552_; 
lean_del_object(v___x_528_);
v_fvarId_552_ = lean_ctor_get(v___x_551_, 0);
lean_inc(v_fvarId_552_);
lean_dec_ref_known(v___x_551_, 1);
v_fvarId_533_ = v_fvarId_552_;
v___y_534_ = v_a_450_;
v___y_535_ = v_a_451_;
v___y_536_ = v_a_452_;
v___y_537_ = v_a_453_;
v___y_538_ = v_a_454_;
v___y_539_ = v_a_455_;
v___y_540_ = v_a_456_;
v___y_541_ = v_a_457_;
goto v___jp_532_;
}
else
{
lean_object* v___y_553_; uint8_t v___y_554_; 
lean_dec(v___x_551_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDeclErased(v___x_465_, v_a_454_, v_a_455_, v_a_456_, v_a_457_);
v___y_553_ = _res.v0;
v___y_554_ = _res.v1;
}
if (v___y_554_ == 0)
{
lean_object* v___x_555_; lean_object* v___x_557_; 
v___x_555_ = lean_st_ref_take(v_a_450_);
lean_inc(v___y_553_);
if (v_isShared_529_ == 0)
{
lean_ctor_set_tag(v___x_528_, 0);
lean_ctor_set(v___x_528_, 0, v___y_553_);
v___x_557_ = v___x_528_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___y_553_);
v___x_557_ = v_reuseFailAlloc_561_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v_fvarId_560_; 
v___x_558_ = lean_array_push(v___x_555_, v___x_557_);
v___x_559_ = lean_st_ref_put(v_a_450_, v___x_558_);
v_fvarId_560_ = lean_ctor_get(v___y_553_, 0);
lean_inc(v_fvarId_560_);
lean_dec(v___y_553_);
v_fvarId_533_ = v_fvarId_560_;
v___y_534_ = v_a_450_;
v___y_535_ = v_a_451_;
v___y_536_ = v_a_452_;
v___y_537_ = v_a_453_;
v___y_538_ = v_a_454_;
v___y_539_ = v_a_455_;
v___y_540_ = v_a_456_;
v___y_541_ = v_a_457_;
goto v___jp_532_;
}
}
else
{
uint8_t v_tag_562_; 
lean_dec(v_tail_531_);
lean_del_object(v___x_528_);
lean_del_object(v___x_524_);
v_tag_562_ = 1;
struct lean_results_1 _res = {v___y_553_, v_tag_562_};
return _res;
}
}
v___jp_532_:
{
uint8_t v___x_542_; 
v___x_542_ = l_List_isEmpty___redArg(v_tail_531_);
if (v___x_542_ == 0)
{
lean_del_object(v___x_524_);
v_fvarId_448_ = v_fvarId_533_;
v_projs_449_ = v_tail_531_;
v_a_450_ = v___y_534_;
v_a_451_ = v___y_535_;
v_a_452_ = v___y_536_;
v_a_453_ = v___y_537_;
v_a_454_ = v___y_538_;
v_a_455_ = v___y_539_;
v_a_456_ = v___y_540_;
v_a_457_ = v___y_541_;
goto _start;
}
else
{
lean_object* v___x_546_; 
lean_dec(v_tail_531_);
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 0, v_fvarId_533_);
v___x_546_ = v___x_524_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_fvarId_533_);
v___x_546_ = v_reuseFailAlloc_548_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
uint8_t v_tag_547_; 
v_tag_547_ = 0;
struct lean_results_1 _res = {v___x_546_, v_tag_547_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_564_; 
lean_dec_ref_known(v_val_522_, 1);
lean_del_object(v___x_524_);
lean_dec_ref(v_args_478_);
lean_dec(v_projs_449_);
v___x_564_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__1, &l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__1_once, _init_l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit_spec__0(v___x_564_, v_a_450_, v_a_451_, v_a_452_, v_a_453_, v_a_454_, v_a_455_, v_a_456_, v_a_457_);
}
}
else
{
lean_del_object(v___x_524_);
lean_dec(v_val_522_);
v___y_480_ = v_a_450_;
v___y_481_ = v_a_451_;
v___y_482_ = v_a_452_;
v___y_483_ = v_a_453_;
v___y_484_ = v_a_454_;
v___y_485_ = v_a_455_;
v___y_486_ = v_a_456_;
v___y_487_ = v_a_457_;
goto v___jp_479_;
}
}
}
else
{
lean_dec(v___x_521_);
v___y_480_ = v_a_450_;
v___y_481_ = v_a_451_;
v___y_482_ = v_a_452_;
v___y_483_ = v_a_453_;
v___y_484_ = v_a_454_;
v___y_485_ = v_a_455_;
v___y_486_ = v_a_456_;
v___y_487_ = v_a_457_;
goto v___jp_479_;
}
v___jp_479_:
{
lean_object* v___y_488_; uint8_t v___y_489_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v___y_484_);
v___y_488_ = _res.v0;
v___y_489_ = _res.v1;
}
if (v___y_489_ == 0)
{
uint8_t v___x_490_; lean_object* v___y_491_; uint8_t v___y_492_; 
v___x_490_ = lean_unbox(v___y_488_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_476_, v___x_490_, v___y_486_, v___y_487_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
if (v___y_492_ == 0)
{
if (lean_obj_tag(v___y_491_) == 1)
{
lean_object* v_val_493_; uint8_t v___x_494_; uint8_t v___x_495_; 
v_val_493_ = lean_ctor_get(v___y_491_, 0);
lean_inc(v_val_493_);
lean_dec_ref_known(v___y_491_, 1);
v___x_494_ = lean_unbox(v___y_488_);
lean_dec(v___y_488_);
v___x_495_ = l_Lean_Compiler_LCNF_Phase_toPurity(v___x_494_);
if (v___x_495_ == 0)
{
lean_object* v_value_496_; 
v_value_496_ = lean_ctor_get(v_val_493_, 1);
if (lean_ptr_tag(v_value_496_) == 0)
{
uint8_t v_recursive_497_; 
v_recursive_497_ = lean_ctor_get_uint8(v_val_493_, sizeof(void*)*3);
if (v_recursive_497_ == 0)
{
lean_object* v_toSignature_498_; lean_object* v_code_499_; lean_object* v___x_500_; lean_object* v___x_501_; uint8_t v___x_502_; 
v_toSignature_498_ = lean_ctor_get(v_val_493_, 0);
lean_inc_ref(v_toSignature_498_);
v_code_499_ = lean_ctor_get(v_value_496_, 0);
lean_inc_ref(v_code_499_);
v___x_500_ = l_Lean_Compiler_LCNF_Decl_getArity___redArg(v_val_493_);
v___x_501_ = lean_array_get_size(v_args_478_);
v___x_502_ = lean_nat_dec_eq(v___x_500_, v___x_501_);
lean_dec(v___x_500_);
if (v___x_502_ == 0)
{
lean_dec_ref(v_code_499_);
lean_dec_ref(v_toSignature_498_);
lean_dec(v_val_493_);
lean_dec_ref(v_args_478_);
lean_dec(v_us_477_);
lean_dec(v_projs_449_);
goto v___jp_459_;
}
else
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v_env_505_; lean_object* v_levelParams_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___y_509_; uint8_t v___y_510_; 
v___x_503_ = l_Lean_Compiler_LCNF_Decl_instantiateParamsLevelParams(v___x_465_, v_val_493_, v_us_477_);
v___x_504_ = lean_st_ref_get(v___y_487_);
v_env_505_ = lean_ctor_get(v___x_504_, 0);
lean_inc_ref(v_env_505_);
lean_dec(v___x_504_);
v_levelParams_506_ = lean_ctor_get(v_toSignature_498_, 1);
lean_inc(v_levelParams_506_);
lean_dec_ref(v_toSignature_498_);
lean_inc(v_projs_449_);
v___x_507_ = l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode(v_env_505_, v_code_499_, v_projs_449_);
lean_dec_ref(v_env_505_);
v___x_508_ = l_Lean_Compiler_LCNF_Code_instantiateValueLevelParams(v___x_507_, v_levelParams_506_, v_us_477_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_betaReduce(v___x_503_, v___x_508_, v_args_478_, v___x_502_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
v___y_509_ = _res.v0;
v___y_510_ = _res.v1;
}
lean_dec_ref(v___x_503_);
if (v___y_510_ == 0)
{
return l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visitCode(v___y_509_, v_projs_449_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
}
else
{
uint8_t v_tag_513_; 
lean_dec(v_projs_449_);
v_tag_513_ = 1;
struct lean_results_1 _res = {v___y_509_, v_tag_513_};
return _res;
}
}
}
else
{
lean_dec(v_val_493_);
lean_dec_ref(v_args_478_);
lean_dec(v_us_477_);
lean_dec(v_projs_449_);
goto v___jp_459_;
}
}
else
{
lean_object* v___x_514_; uint8_t v_tag_515_; 
lean_dec(v_val_493_);
lean_dec_ref(v_args_478_);
lean_dec(v_us_477_);
lean_dec(v_projs_449_);
v___x_514_ = lean_box(0);
v_tag_515_ = 0;
struct lean_results_1 _res = {v___x_514_, v_tag_515_};
return _res;
}
}
else
{
lean_dec(v_val_493_);
lean_dec_ref(v_args_478_);
lean_dec(v_us_477_);
lean_dec(v_projs_449_);
goto v___jp_462_;
}
}
else
{
lean_dec(v___y_491_);
lean_dec(v___y_488_);
lean_dec_ref(v_args_478_);
lean_dec(v_us_477_);
lean_dec(v_projs_449_);
goto v___jp_462_;
}
}
else
{
uint8_t v_tag_516_; 
lean_dec(v___y_488_);
lean_dec_ref(v_args_478_);
lean_dec(v_us_477_);
lean_dec(v_projs_449_);
v_tag_516_ = 1;
struct lean_results_1 _res = {v___y_491_, v_tag_516_};
return _res;
}
}
else
{
uint8_t v_tag_517_; 
lean_dec_ref(v_args_478_);
lean_dec(v_us_477_);
lean_dec(v_declName_476_);
lean_dec(v_projs_449_);
v_tag_517_ = 1;
struct lean_results_1 _res = {v___y_488_, v_tag_517_};
return _res;
}
}
}
default: 
{
lean_object* v___x_568_; uint8_t v_tag_569_; 
lean_dec(v_value_470_);
lean_dec(v_projs_449_);
v___x_568_ = lean_box(0);
v_tag_569_ = 0;
struct lean_results_1 _res = {v___x_568_, v_tag_569_};
return _res;
}
}
}
else
{
lean_object* v___x_570_; uint8_t v_tag_571_; 
lean_dec(v___y_467_);
lean_dec(v_projs_449_);
v___x_570_ = lean_box(0);
v_tag_571_ = 0;
struct lean_results_1 _res = {v___x_570_, v_tag_571_};
return _res;
}
}
else
{
uint8_t v_tag_572_; 
lean_dec(v_projs_449_);
v_tag_572_ = 1;
struct lean_results_1 _res = {v___y_467_, v_tag_572_};
return _res;
}
v___jp_459_:
{
lean_object* v___x_460_; uint8_t v_tag_461_; 
v___x_460_ = lean_box(0);
v_tag_461_ = 0;
struct lean_results_1 _res = {v___x_460_, v_tag_461_};
return _res;
}
v___jp_462_:
{
lean_object* v___x_463_; uint8_t v_tag_464_; 
v___x_463_ = lean_box(0);
v_tag_464_ = 0;
struct lean_results_1 _res = {v___x_463_, v_tag_464_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visitCode(lean_object* v_code_573_, lean_object* v_projs_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_){
_start:
{
switch(lean_ptr_tag(v_code_573_))
{
case 0:
{
lean_object* v_decl_584_; lean_object* v_k_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; 
v_decl_584_ = lean_ctor_get(v_code_573_, 0);
lean_inc_ref(v_decl_584_);
v_k_585_ = lean_ctor_get(v_code_573_, 1);
lean_inc_ref(v_k_585_);
lean_dec_ref_known(v_code_573_, 2);
v___x_586_ = lean_st_ref_take(v_a_575_);
v___x_587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_587_, 0, v_decl_584_);
v___x_588_ = lean_array_push(v___x_586_, v___x_587_);
v___x_589_ = lean_st_ref_put(v_a_575_, v___x_588_);
v_code_573_ = v_k_585_;
goto _start;
}
case 1:
{
lean_object* v_decl_592_; lean_object* v_k_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; 
v_decl_592_ = lean_ctor_get(v_code_573_, 0);
lean_inc_ref(v_decl_592_);
v_k_593_ = lean_ctor_get(v_code_573_, 1);
lean_inc_ref(v_k_593_);
lean_dec_ref_known(v_code_573_, 2);
v___x_594_ = lean_st_ref_take(v_a_575_);
v___x_595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_595_, 0, v_decl_592_);
v___x_596_ = lean_array_push(v___x_594_, v___x_595_);
v___x_597_ = lean_st_ref_put(v_a_575_, v___x_596_);
v_code_573_ = v_k_593_;
goto _start;
}
case 5:
{
lean_object* v_fvarId_600_; 
v_fvarId_600_ = lean_ctor_get(v_code_573_, 0);
lean_inc(v_fvarId_600_);
lean_dec_ref_known(v_code_573_, 1);
return l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit(v_fvarId_600_, v_projs_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_);
}
default: 
{
uint8_t v___x_603_; lean_object* v___y_604_; uint8_t v___y_605_; 
lean_dec(v_projs_574_);
v___x_603_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_603_, v_code_573_, v_a_580_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
lean_dec_ref(v_code_573_);
if (v___y_605_ == 0)
{
lean_object* v___x_606_; uint8_t v_tag_607_; 
lean_dec(v___y_604_);
v___x_606_ = lean_box(0);
v_tag_607_ = 0;
struct lean_results_1 _res = {v___x_606_, v_tag_607_};
return _res;
}
else
{
uint8_t v_tag_608_; 
v_tag_608_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_608_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visitCode___boxed(lean_object* v_code_609_, lean_object* v_projs_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_){
_start:
{
lean_object* v_res_620_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visitCode(v_code_609_, v_projs_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_);
v_res_620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_620_, 0, _res.v0);
}
lean_dec(v_a_618_);
lean_dec_ref(v_a_617_);
lean_dec(v_a_616_);
lean_dec_ref(v_a_615_);
lean_dec_ref(v_a_614_);
lean_dec(v_a_613_);
lean_dec_ref(v_a_612_);
lean_dec(v_a_611_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit___boxed(lean_object* v_fvarId_621_, lean_object* v_projs_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_){
_start:
{
lean_object* v_res_632_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit(v_fvarId_621_, v_projs_622_, v_a_623_, v_a_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_);
v_res_632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_632_, 0, _res.v0);
}
lean_dec(v_a_630_);
lean_dec_ref(v_a_629_);
lean_dec(v_a_628_);
lean_dec_ref(v_a_627_);
lean_dec_ref(v_a_626_);
lean_dec(v_a_625_);
lean_dec_ref(v_a_624_);
lean_dec(v_a_623_);
return v_res_632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_inlineProjInst_x3f(lean_object* v_e_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
if (lean_obj_tag(v_e_633_) == 2)
{
lean_object* v_idx_642_; lean_object* v_struct_643_; lean_object* v___y_644_; uint8_t v___y_645_; 
v_idx_642_ = lean_ctor_get(v_e_633_, 1);
lean_inc(v_idx_642_);
v_struct_643_ = lean_ctor_get(v_e_633_, 2);
lean_inc_n(v_struct_643_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_struct_643_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v___y_644_ = _res.v0;
v___y_645_ = _res.v1;
}
if (v___y_645_ == 0)
{
lean_object* v___y_646_; uint8_t v___y_647_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isClass_x3f___redArg(v___y_644_, v_a_640_);
v___y_646_ = _res.v0;
v___y_647_ = _res.v1;
}
lean_dec(v___y_644_);
if (v___y_647_ == 0)
{
if (!lean_is_scalar(v___y_646_))
{
uint8_t v___x_650_; lean_object* v___y_651_; uint8_t v___y_652_; 
lean_dec_ref_known(v___y_646_, 1);
v___x_650_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetValue_inferType(v___x_650_, v_e_633_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v___y_651_ = _res.v0;
v___y_652_ = _res.v1;
}
if (v___y_652_ == 0)
{
lean_object* v___y_653_; uint8_t v___y_654_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isClass_x3f___redArg(v___y_651_, v_a_640_);
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
lean_dec(v___y_651_);
if (v___y_654_ == 0)
{
if (!lean_is_scalar(v___y_653_))
{
lean_object* v___x_678_; uint8_t v_tag_679_; 
lean_dec_ref_known(v___y_653_, 1);
lean_dec(v_struct_643_);
lean_dec(v_idx_642_);
v___x_678_ = lean_box(0);
v_tag_679_ = 0;
struct lean_results_1 _res = {v___x_678_, v_tag_679_};
return _res;
}
else
{
lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___y_659_; uint8_t v___y_660_; 
v___x_655_ = lean_box(0);
v___x_656_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_656_, 0, v_idx_642_);
lean_ctor_set(v___x_656_, 1, v___x_655_);
v___x_657_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_pruneCode___closed__0));
v___x_658_ = lean_st_mk_ref(v___x_657_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_InlineProj_0__Lean_Compiler_LCNF_Simp_inlineProjInst_x3f_visit(v_struct_643_, v___x_656_, v___x_658_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
lean_object* v___x_661_; 
v___x_661_ = lean_st_ref_get(v___x_658_);
lean_dec(v___x_658_);
if (lean_obj_tag(v___y_659_) == 1)
{
lean_object* v_val_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_671_; 
v_val_662_ = lean_ctor_get(v___y_659_, 0);
v_isSharedCheck_671_ = !lean_is_exclusive(v___y_659_);
if (v_isSharedCheck_671_ == 0)
{
v___x_664_ = v___y_659_;
v_isShared_665_ = v_isSharedCheck_671_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_val_662_);
lean_dec(v___y_659_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_671_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_661_);
lean_ctor_set(v___x_666_, 1, v_val_662_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 0, v___x_666_);
v___x_668_ = v___x_664_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v___x_666_);
v___x_668_ = v_reuseFailAlloc_670_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
uint8_t v_tag_669_; 
v_tag_669_ = 0;
struct lean_results_1 _res = {v___x_668_, v_tag_669_};
return _res;
}
}
}
else
{
lean_object* v___y_672_; uint8_t v___y_673_; 
lean_dec(v___y_659_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCodeDecls(v___x_650_, v___x_661_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
lean_dec(v___x_661_);
if (v___y_673_ == 0)
{
lean_object* v___x_674_; uint8_t v_tag_675_; 
lean_dec(v___y_672_);
v___x_674_ = lean_box(0);
v_tag_675_ = 0;
struct lean_results_1 _res = {v___x_674_, v_tag_675_};
return _res;
}
else
{
uint8_t v_tag_676_; 
v_tag_676_ = 1;
struct lean_results_1 _res = {v___y_672_, v_tag_676_};
return _res;
}
}
}
else
{
uint8_t v_tag_677_; 
lean_dec(v___x_658_);
v_tag_677_ = 1;
struct lean_results_1 _res = {v___y_659_, v_tag_677_};
return _res;
}
}
}
else
{
uint8_t v_tag_680_; 
lean_dec(v_struct_643_);
lean_dec(v_idx_642_);
v_tag_680_ = 1;
struct lean_results_1 _res = {v___y_653_, v_tag_680_};
return _res;
}
}
else
{
uint8_t v_tag_681_; 
lean_dec(v_struct_643_);
lean_dec(v_idx_642_);
v_tag_681_ = 1;
struct lean_results_1 _res = {v___y_651_, v_tag_681_};
return _res;
}
}
else
{
lean_object* v___x_648_; uint8_t v_tag_649_; 
lean_dec(v_struct_643_);
lean_dec_ref_known(v_e_633_, 3);
lean_dec(v_idx_642_);
v___x_648_ = lean_box(0);
v_tag_649_ = 0;
struct lean_results_1 _res = {v___x_648_, v_tag_649_};
return _res;
}
}
else
{
uint8_t v_tag_682_; 
lean_dec(v_struct_643_);
lean_dec_ref_known(v_e_633_, 3);
lean_dec(v_idx_642_);
v_tag_682_ = 1;
struct lean_results_1 _res = {v___y_646_, v_tag_682_};
return _res;
}
}
else
{
uint8_t v_tag_683_; 
lean_dec(v_struct_643_);
lean_dec_ref_known(v_e_633_, 3);
lean_dec(v_idx_642_);
v_tag_683_ = 1;
struct lean_results_1 _res = {v___y_644_, v_tag_683_};
return _res;
}
}
else
{
lean_object* v___x_684_; uint8_t v_tag_685_; 
lean_dec(v_e_633_);
v___x_684_ = lean_box(0);
v_tag_685_ = 0;
struct lean_results_1 _res = {v___x_684_, v_tag_685_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_inlineProjInst_x3f___boxed(lean_object* v_e_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_inlineProjInst_x3f(v_e_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
lean_dec_ref(v_a_689_);
lean_dec(v_a_688_);
lean_dec_ref(v_a_687_);
return v_res_695_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_InlineProj(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_InlineProj(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_InlineProj(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_InlineProj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_InlineProj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_InlineProj(builtin);
}
#ifdef __cplusplus
}
#endif
