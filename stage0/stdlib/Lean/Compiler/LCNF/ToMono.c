// Lean compiler output
// Module: Lean.Compiler.LCNF.ToMono
// Imports: public import Lean.Compiler.ImplementedByAttr public import Lean.Compiler.LCNF.InferType public import Lean.Compiler.NoncomputableAttr public import Lean.Compiler.LCNF.MonoTypes import Init.While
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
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
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_anyExpr;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addLetDecl(uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_toMonoType(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isTypeFormerType(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_hasTrivialStructure_x3f(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getMonoDecl_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_isErased(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Compiler_LCNF_Arg_toLetValue___redArg(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedLetValue_default___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
lean_object* l_Lean_Compiler_getImplementedBy_x3f(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkParam(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_addFunDecl(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_saveMono___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instBEqFVarId_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_instHashableFVarId_hash___boxed(lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_toMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_toMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_toMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_toMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_argToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqFVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_argToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_argToMono___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_argToMono___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableFVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_argToMono___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_argToMono___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_argToMono___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_argToMono___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_argToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_argToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_argsToMonoWithFnType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_argsToMonoWithFnType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_ctorAppToMono___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_ctorAppToMono___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ctorAppToMono___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ctorAppToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ctorAppToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__2 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__3 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__4 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__4_value;
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__2_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__1_value),LEAN_SCALAR_PTR_LITERAL(255, 113, 137, 82, 82, 132, 58, 248)}};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "lcInv"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__4_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__3_value),LEAN_SCALAR_PTR_LITERAL(246, 129, 23, 78, 51, 209, 87, 155)}};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__4_value;
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__5_value;
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__5_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__7_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__6_value),LEAN_SCALAR_PTR_LITERAL(51, 81, 163, 94, 71, 156, 90, 186)}};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__7_value;
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__5_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__9_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__8_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__9_value;
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Compiler.LCNF.ToMono"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__10_value;
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Compiler.LCNF.LetValue.toMono"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__11_value;
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__12 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__12_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_LetValue_toMono___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__13;
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__14 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__14_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_LetValue_toMono___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__14_value)}};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___closed__15 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__15_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetValue_toMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_toMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_toMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "Lean.Compiler.LCNF.mkFieldParamsForComputedFields"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFieldParamsForComputedFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFieldParamsForComputedFields___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Code_toMono___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "expected inductive type"};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Compiler.LCNF.Code.toMono"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Code_toMono___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_Code_toMono___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunImp"};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_Code_toMono___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Compiler.LCNF.Basic"};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Code_toMono___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__4;
static lean_once_cell_t l_Lean_Compiler_LCNF_Code_toMono___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__5;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__5_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__6_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__5_value;
static const lean_string_object l_Lean_Compiler_LCNF_Code_toMono___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__5_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__7_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__6_value),LEAN_SCALAR_PTR_LITERAL(210, 189, 86, 121, 130, 22, 242, 236)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__7_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__5_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_Code_toMono___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__8_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__9_value;
static const lean_string_object l_Lean_Compiler_LCNF_Code_toMono___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__10_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__10_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__11_value;
static const lean_string_object l_Lean_Compiler_LCNF_Code_toMono___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__12 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__12_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__12_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__13 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__13_value;
static const lean_string_object l_Lean_Compiler_LCNF_Code_toMono___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__14 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__14_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__14_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__15 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__15_value;
static const lean_string_object l_Lean_Compiler_LCNF_Code_toMono___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "USize"};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__16 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__16_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__16_value),LEAN_SCALAR_PTR_LITERAL(109, 217, 26, 131, 232, 198, 207, 245)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__17 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__17_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Array"};
static const lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__18 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__18_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__19 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__19_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "FloatArray"};
static const lean_object* l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(159, 8, 149, 159, 140, 65, 145, 29)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__20 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__20_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__21 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__21_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__22 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__22_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__23 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__23_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Thunk"};
static const lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(85, 24, 139, 128, 157, 117, 211, 220)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__24 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__24_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Task"};
static const lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Code_toMono___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(189, 131, 95, 48, 7, 243, 177, 18)}};
static const lean_object* l_Lean_Compiler_LCNF_Code_toMono___closed__25 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_toMono___closed__25_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "assertion violation: c.alts.size == 1\n  "};
static const lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_trivialStructToMono___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Compiler.LCNF.trivialStructToMono"};
static const lean_object* l_Lean_Compiler_LCNF_trivialStructToMono___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_trivialStructToMono___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_trivialStructToMono___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_trivialStructToMono___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_trivialStructToMono___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "assertion violation: ctorName == info.ctorName\n  "};
static const lean_object* l_Lean_Compiler_LCNF_trivialStructToMono___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_trivialStructToMono___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_trivialStructToMono___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_trivialStructToMono___closed__3;
static const lean_string_object l_Lean_Compiler_LCNF_trivialStructToMono___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "assertion violation: info.fieldIdx < ps.size\n  "};
static const lean_object* l_Lean_Compiler_LCNF_trivialStructToMono___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_trivialStructToMono___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_trivialStructToMono___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_trivialStructToMono___closed__5;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3;
static lean_once_cell_t l_Lean_Compiler_LCNF_trivialStructToMono___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_trivialStructToMono___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_trivialStructToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__4(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_impl"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__3_value),LEAN_SCALAR_PTR_LITERAL(130, 78, 106, 49, 240, 167, 66, 80)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected constructor"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6(lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Compiler.LCNF.casesTaskToMono"};
static const lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "get"};
static const lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(189, 131, 95, 48, 7, 243, 177, 18)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(19, 166, 147, 197, 228, 63, 159, 146)}};
static const lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesTaskToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Compiler.LCNF.casesThunkToMono"};
static const lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__1;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(85, 24, 139, 128, 157, 117, 211, 220)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(27, 110, 84, 99, 226, 14, 63, 127)}};
static const lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PUnit"};
static const lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 158, 141, 176, 162, 235, 153)}};
static const lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__7_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__8;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesThunkToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Compiler.LCNF.casesFloat32ToMono"};
static const lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toModel"};
static const lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(100, 9, 102, 51, 239, 149, 150, 6)}};
static const lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Compiler.LCNF.casesFloatToMono"};
static const lean_object* l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__1;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(34, 196, 85, 139, 247, 89, 238, 57)}};
static const lean_object* l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloatToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Compiler.LCNF.casesStringToMono"};
static const lean_object* l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "toByteArray"};
static const lean_object* l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(162, 189, 23, 98, 222, 233, 190, 57)}};
static const lean_object* l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesStringToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Compiler.LCNF.casesFloatArrayToMono"};
static const lean_object* l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(159, 8, 149, 159, 140, 65, 145, 29)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(81, 91, 150, 235, 33, 239, 26, 16)}};
static const lean_object* l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Compiler.LCNF.casesByteArrayToMono"};
static const lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__1;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(106, 177, 159, 83, 171, 235, 26, 160)}};
static const lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Compiler.LCNF.casesArrayToMono"};
static const lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toList"};
static const lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(236, 208, 194, 233, 254, 64, 157, 114)}};
static const lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesArrayToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Compiler.LCNF.casesUIntToMono"};
static const lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__2;
static const lean_string_object l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toBitVec"};
static const lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesUIntToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natZero"};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(64, 77, 91, 107, 150, 196, 51, 157)}};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "intZero"};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(175, 223, 173, 123, 47, 34, 50, 67)}};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__6;
static const lean_string_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__8_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(192, 66, 133, 102, 95, 170, 134, 92)}};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__8_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "isNeg"};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(104, 77, 119, 5, 20, 206, 20, 211)}};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__10_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__7;
static const lean_string_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decLt"};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__12_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(168, 105, 33, 134, 172, 206, 181, 195)}};
static const lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__12 = (const lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__12_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "negSucc"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 236, 205, 0, 179, 53, 99, 201)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "natAbs"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 186, 174, 182, 213, 167, 94, 168)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__9_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__10_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__9_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__10_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "abs"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__4_value),LEAN_SCALAR_PTR_LITERAL(11, 180, 28, 55, 197, 20, 206, 35)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "one"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__3_value),LEAN_SCALAR_PTR_LITERAL(167, 166, 239, 19, 130, 98, 40, 185)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sub"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__7_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__5_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__8_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__7_value),LEAN_SCALAR_PTR_LITERAL(9, 137, 41, 185, 216, 152, 145, 196)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__8_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesIntToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__6_value),LEAN_SCALAR_PTR_LITERAL(147, 155, 141, 233, 87, 0, 52, 207)}};
static const lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "isZero"};
static const lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(65, 194, 46, 57, 180, 54, 219, 130)}};
static const lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__4_value;
static const lean_string_object l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decEq"};
static const lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_LetValue_toMono___closed__5_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__9_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(13, 188, 70, 193, 211, 173, 121, 176)}};
static const lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesNatToMono___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_toMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_toMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_toMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloatToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesStringToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_trivialStructToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_toMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesTaskToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesThunkToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloat32ToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloatToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloatToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesStringToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesStringToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloatArrayToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloatArrayToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesByteArrayToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesArrayToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesUIntToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesIntToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesIntToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesNatToMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesNatToMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Code_toMono___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_toMono(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_toMono___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toMono_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toMono_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toMono___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toMono___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_toMono___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_toMono___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_toMono___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_toMono___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_toMono___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toMono"};
static const lean_object* l_Lean_Compiler_LCNF_toMono___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_toMono___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_toMono___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_toMono___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 72, 84, 185, 246, 162, 165, 228)}};
static const lean_object* l_Lean_Compiler_LCNF_toMono___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_toMono___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_toMono___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_toMono___closed__2_value),((lean_object*)&l_Lean_Compiler_LCNF_toMono___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_toMono___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_toMono___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_toMono = (const lean_object*)&l_Lean_Compiler_LCNF_toMono___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_toMono___closed__1_value),LEAN_SCALAR_PTR_LITERAL(209, 219, 170, 209, 222, 12, 94, 82)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ToMono"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(206, 213, 106, 42, 86, 241, 124, 56)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(247, 243, 51, 59, 0, 163, 178, 192)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(138, 36, 50, 250, 127, 60, 38, 40)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(88, 144, 253, 182, 89, 128, 119, 217)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(145, 161, 241, 253, 80, 60, 193, 46)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(104, 59, 249, 219, 158, 31, 128, 205)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(25, 27, 53, 217, 235, 25, 86, 66)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(252, 41, 14, 40, 231, 191, 209, 206)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 25, 250, 149, 42, 149, 98, 101)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(111, 16, 206, 127, 24, 211, 135, 93)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(120, 134, 59, 125, 71, 39, 210, 179)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1770774466) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(203, 42, 10, 85, 186, 109, 216, 155)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(48, 197, 191, 160, 255, 168, 81, 88)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 210, 128, 230, 105, 208, 140, 127)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(141, 169, 189, 240, 156, 89, 230, 119)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_3_; lean_object* v_value_4_; lean_object* v_tail_5_; lean_object* v___x_7_; uint8_t v_isShared_8_; uint8_t v_isSharedCheck_28_; 
v_key_3_ = lean_ctor_get(v_x_2_, 0);
v_value_4_ = lean_ctor_get(v_x_2_, 1);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v_isSharedCheck_28_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_28_ == 0)
{
v___x_7_ = v_x_2_;
v_isShared_8_ = v_isSharedCheck_28_;
goto v_resetjp_6_;
}
else
{
lean_inc(v_tail_5_);
lean_inc(v_value_4_);
lean_inc(v_key_3_);
lean_dec(v_x_2_);
v___x_7_ = lean_box(0);
v_isShared_8_ = v_isSharedCheck_28_;
goto v_resetjp_6_;
}
v_resetjp_6_:
{
lean_object* v___x_9_; uint64_t v___x_10_; uint64_t v___x_11_; uint64_t v___x_12_; uint64_t v_fold_13_; uint64_t v___x_14_; uint64_t v___x_15_; uint64_t v___x_16_; size_t v___x_17_; size_t v___x_18_; size_t v___x_19_; size_t v___x_20_; size_t v___x_21_; lean_object* v___x_22_; lean_object* v___x_24_; 
v___x_9_ = lean_array_get_size(v_x_1_);
v___x_10_ = l_Lean_instHashableFVarId_hash(v_key_3_);
v___x_11_ = 32ULL;
v___x_12_ = lean_uint64_shift_right(v___x_10_, v___x_11_);
v_fold_13_ = lean_uint64_xor(v___x_10_, v___x_12_);
v___x_14_ = 16ULL;
v___x_15_ = lean_uint64_shift_right(v_fold_13_, v___x_14_);
v___x_16_ = lean_uint64_xor(v_fold_13_, v___x_15_);
v___x_17_ = lean_uint64_to_usize(v___x_16_);
v___x_18_ = lean_usize_of_nat(v___x_9_);
v___x_19_ = ((size_t)1ULL);
v___x_20_ = lean_usize_sub(v___x_18_, v___x_19_);
v___x_21_ = lean_usize_land(v___x_17_, v___x_20_);
v___x_22_ = lean_array_uget_borrowed(v_x_1_, v___x_21_);
lean_inc(v___x_22_);
if (v_isShared_8_ == 0)
{
lean_ctor_set(v___x_7_, 2, v___x_22_);
v___x_24_ = v___x_7_;
goto v_reusejp_23_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_key_3_);
lean_ctor_set(v_reuseFailAlloc_27_, 1, v_value_4_);
lean_ctor_set(v_reuseFailAlloc_27_, 2, v___x_22_);
v___x_24_ = v_reuseFailAlloc_27_;
goto v_reusejp_23_;
}
v_reusejp_23_:
{
lean_object* v___x_25_; 
v___x_25_ = lean_array_uset(v_x_1_, v___x_21_, v___x_24_);
v_x_1_ = v___x_25_;
v_x_2_ = v_tail_5_;
goto _start;
}
}
}
else
{
return v_x_1_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2___redArg(lean_object* v_i_29_, lean_object* v_source_30_, lean_object* v_target_31_){
_start:
{
lean_object* v___x_32_; uint8_t v___x_33_; 
v___x_32_ = lean_array_get_size(v_source_30_);
v___x_33_ = lean_nat_dec_lt(v_i_29_, v___x_32_);
if (v___x_33_ == 0)
{
lean_dec_ref(v_source_30_);
lean_dec(v_i_29_);
return v_target_31_;
}
else
{
lean_object* v_xs_34_; lean_object* v_es_35_; lean_object* v___x_36_; lean_object* v_source_37_; lean_object* v_target_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v_xs_34_ = lean_ensure_exclusive_array(v_source_30_);
v_es_35_ = lean_array_fget_borrowed(v_xs_34_, v_i_29_);
v___x_36_ = lean_box(0);
v_source_37_ = lean_array_fset_exclusive_no_dec(v_xs_34_, v_i_29_, v___x_36_);
v_target_38_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2_spec__3___redArg(v_target_31_, v_es_35_);
v___x_39_ = lean_unsigned_to_nat(1u);
v___x_40_ = lean_nat_add(v_i_29_, v___x_39_);
lean_dec(v_i_29_);
v_i_29_ = v___x_40_;
v_source_30_ = v_source_37_;
v_target_31_ = v_target_38_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1___redArg(lean_object* v_data_42_){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v_nbuckets_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_43_ = lean_array_get_size(v_data_42_);
v___x_44_ = lean_unsigned_to_nat(2u);
v_nbuckets_45_ = lean_nat_mul(v___x_43_, v___x_44_);
v___x_46_ = lean_unsigned_to_nat(0u);
v___x_47_ = lean_box(0);
v___x_48_ = lean_mk_array(v_nbuckets_45_, v___x_47_);
v___x_49_ = lean_array_propagate_mark(v_data_42_, v___x_48_);
v___x_50_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2___redArg(v___x_46_, v_data_42_, v___x_49_);
return v___x_50_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___redArg(lean_object* v_a_51_, lean_object* v_x_52_){
_start:
{
if (!lean_is_scalar(v_x_52_))
{
lean_object* v_key_54_; lean_object* v_tail_55_; uint8_t v___x_56_; 
v_key_54_ = lean_ctor_get(v_x_52_, 0);
v_tail_55_ = lean_ctor_get(v_x_52_, 2);
v___x_56_ = l_Lean_instBEqFVarId_beq(v_key_54_, v_a_51_);
if (v___x_56_ == 0)
{
v_x_52_ = v_tail_55_;
goto _start;
}
else
{
return v___x_56_;
}
}
else
{
uint8_t v___x_53_; 
v___x_53_ = 0;
return v___x_53_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___redArg___boxed(lean_object* v_a_58_, lean_object* v_x_59_){
_start:
{
uint8_t v_res_60_; lean_object* v_r_61_; 
v_res_60_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___redArg(v_a_58_, v_x_59_);
lean_dec(v_x_59_);
lean_dec(v_a_58_);
v_r_61_ = lean_box(v_res_60_);
return v_r_61_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0___redArg(lean_object* v_m_62_, lean_object* v_a_63_, lean_object* v_b_64_){
_start:
{
lean_object* v_size_65_; lean_object* v_buckets_66_; lean_object* v___x_67_; uint64_t v___x_68_; uint64_t v___x_69_; uint64_t v___x_70_; uint64_t v_fold_71_; uint64_t v___x_72_; uint64_t v___x_73_; uint64_t v___x_74_; size_t v___x_75_; size_t v___x_76_; size_t v___x_77_; size_t v___x_78_; size_t v___x_79_; lean_object* v_bkt_80_; uint8_t v___x_81_; 
v_size_65_ = lean_ctor_get(v_m_62_, 0);
v_buckets_66_ = lean_ctor_get(v_m_62_, 1);
v___x_67_ = lean_array_get_size(v_buckets_66_);
v___x_68_ = l_Lean_instHashableFVarId_hash(v_a_63_);
v___x_69_ = 32ULL;
v___x_70_ = lean_uint64_shift_right(v___x_68_, v___x_69_);
v_fold_71_ = lean_uint64_xor(v___x_68_, v___x_70_);
v___x_72_ = 16ULL;
v___x_73_ = lean_uint64_shift_right(v_fold_71_, v___x_72_);
v___x_74_ = lean_uint64_xor(v_fold_71_, v___x_73_);
v___x_75_ = lean_uint64_to_usize(v___x_74_);
v___x_76_ = lean_usize_of_nat(v___x_67_);
v___x_77_ = ((size_t)1ULL);
v___x_78_ = lean_usize_sub(v___x_76_, v___x_77_);
v___x_79_ = lean_usize_land(v___x_75_, v___x_78_);
v_bkt_80_ = lean_array_uget_borrowed(v_buckets_66_, v___x_79_);
v___x_81_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___redArg(v_a_63_, v_bkt_80_);
if (v___x_81_ == 0)
{
lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_102_; 
lean_inc_ref(v_buckets_66_);
lean_inc(v_size_65_);
v_isSharedCheck_102_ = !lean_is_exclusive(v_m_62_);
if (v_isSharedCheck_102_ == 0)
{
lean_object* v_unused_103_; lean_object* v_unused_104_; 
v_unused_103_ = lean_ctor_get(v_m_62_, 1);
lean_dec(v_unused_103_);
v_unused_104_ = lean_ctor_get(v_m_62_, 0);
lean_dec(v_unused_104_);
v___x_83_ = v_m_62_;
v_isShared_84_ = v_isSharedCheck_102_;
goto v_resetjp_82_;
}
else
{
lean_dec(v_m_62_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_102_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___x_85_; lean_object* v_size_x27_86_; lean_object* v___x_87_; lean_object* v_buckets_x27_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_85_ = lean_unsigned_to_nat(1u);
v_size_x27_86_ = lean_nat_add(v_size_65_, v___x_85_);
lean_dec(v_size_65_);
lean_inc(v_bkt_80_);
v___x_87_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_87_, 0, v_a_63_);
lean_ctor_set(v___x_87_, 1, v_b_64_);
lean_ctor_set(v___x_87_, 2, v_bkt_80_);
v_buckets_x27_88_ = lean_array_uset(v_buckets_66_, v___x_79_, v___x_87_);
v___x_89_ = lean_unsigned_to_nat(4u);
v___x_90_ = lean_nat_mul(v_size_x27_86_, v___x_89_);
v___x_91_ = lean_unsigned_to_nat(3u);
v___x_92_ = lean_nat_div(v___x_90_, v___x_91_);
lean_dec(v___x_90_);
v___x_93_ = lean_array_get_size(v_buckets_x27_88_);
v___x_94_ = lean_nat_dec_le(v___x_92_, v___x_93_);
lean_dec(v___x_92_);
if (v___x_94_ == 0)
{
lean_object* v_val_95_; lean_object* v___x_97_; 
v_val_95_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1___redArg(v_buckets_x27_88_);
if (v_isShared_84_ == 0)
{
lean_ctor_set(v___x_83_, 1, v_val_95_);
lean_ctor_set(v___x_83_, 0, v_size_x27_86_);
v___x_97_ = v___x_83_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v_size_x27_86_);
lean_ctor_set(v_reuseFailAlloc_98_, 1, v_val_95_);
v___x_97_ = v_reuseFailAlloc_98_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
return v___x_97_;
}
}
else
{
lean_object* v___x_100_; 
if (v_isShared_84_ == 0)
{
lean_ctor_set(v___x_83_, 1, v_buckets_x27_88_);
lean_ctor_set(v___x_83_, 0, v_size_x27_86_);
v___x_100_ = v___x_83_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_size_x27_86_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v_buckets_x27_88_);
v___x_100_ = v_reuseFailAlloc_101_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
return v___x_100_;
}
}
}
}
else
{
lean_dec(v_b_64_);
lean_dec(v_a_63_);
return v_m_62_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_toMono___redArg(lean_object* v_param_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v_fvarId_111_; lean_object* v_type_112_; lean_object* v___y_114_; lean_object* v___y_115_; lean_object* v___y_116_; uint8_t v___x_123_; 
v_fvarId_111_ = lean_ctor_get(v_param_105_, 0);
v_type_112_ = lean_ctor_get(v_param_105_, 2);
lean_inc_ref(v_type_112_);
v___x_123_ = l_Lean_Compiler_LCNF_isTypeFormerType(v_type_112_);
if (v___x_123_ == 0)
{
v___y_114_ = v_a_107_;
v___y_115_ = v_a_108_;
v___y_116_ = v_a_109_;
goto v___jp_113_;
}
else
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_124_ = lean_st_ref_take(v_a_106_);
v___x_125_ = lean_box(0);
lean_inc(v_fvarId_111_);
v___x_126_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0___redArg(v___x_124_, v_fvarId_111_, v___x_125_);
v___x_127_ = lean_st_ref_put(v_a_106_, v___x_126_);
v___y_114_ = v_a_107_;
v___y_115_ = v_a_108_;
v___y_116_ = v_a_109_;
goto v___jp_113_;
}
v___jp_113_:
{
lean_object* v___y_117_; uint8_t v___y_118_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_type_112_, v___y_115_, v___y_116_);
v___y_117_ = _res.v0;
v___y_118_ = _res.v1;
}
if (v___y_118_ == 0)
{
uint8_t v___x_119_; 
v___x_119_ = 0;
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamImp___redArg(v___x_119_, v_param_105_, v___y_117_, v___y_114_);
}
else
{
uint8_t v_tag_122_; 
lean_dec_ref(v_param_105_);
v_tag_122_ = 1;
struct lean_results_1 _res = {v___y_117_, v_tag_122_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_toMono___redArg___boxed(lean_object* v_param_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_){
_start:
{
lean_object* v_res_134_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_toMono___redArg(v_param_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
lean_dec(v_a_130_);
lean_dec(v_a_129_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_toMono(lean_object* v_param_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
return l_Lean_Compiler_LCNF_Param_toMono___redArg(v_param_135_, v_a_136_, v_a_138_, v_a_139_, v_a_140_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_toMono___boxed(lean_object* v_param_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v_res_151_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_toMono(v_param_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_);
v_res_151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_151_, 0, _res.v0);
}
lean_dec(v_a_149_);
lean_dec_ref(v_a_148_);
lean_dec(v_a_147_);
lean_dec_ref(v_a_146_);
lean_dec(v_a_145_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0(lean_object* v_00_u03b2_152_, lean_object* v_m_153_, lean_object* v_a_154_, lean_object* v_b_155_){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0___redArg(v_m_153_, v_a_154_, v_b_155_);
return v___x_156_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0(lean_object* v_00_u03b2_157_, lean_object* v_a_158_, lean_object* v_x_159_){
_start:
{
uint8_t v___x_160_; 
v___x_160_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___redArg(v_a_158_, v_x_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___boxed(lean_object* v_00_u03b2_161_, lean_object* v_a_162_, lean_object* v_x_163_){
_start:
{
uint8_t v_res_164_; lean_object* v_r_165_; 
v_res_164_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0(v_00_u03b2_161_, v_a_162_, v_x_163_);
lean_dec(v_x_163_);
lean_dec(v_a_162_);
v_r_165_ = lean_box(v_res_164_);
return v_r_165_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1(lean_object* v_00_u03b2_166_, lean_object* v_data_167_){
_start:
{
lean_object* v___x_168_; 
v___x_168_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1___redArg(v_data_167_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_169_, lean_object* v_i_170_, lean_object* v_source_171_, lean_object* v_target_172_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2___redArg(v_i_170_, v_source_171_, v_target_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_174_, lean_object* v_x_175_, lean_object* v_x_176_){
_start:
{
lean_object* v___x_177_; 
v___x_177_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__1_spec__2_spec__3___redArg(v_x_175_, v_x_176_);
return v___x_177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_argToMono___redArg(lean_object* v_arg_180_, lean_object* v_a_181_){
_start:
{
if (lean_obj_tag(v_arg_180_) == 1)
{
lean_object* v_fvarId_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v_fvarId_183_ = lean_ctor_get(v_arg_180_, 0);
v___x_184_ = ((lean_object*)(l_Lean_Compiler_LCNF_argToMono___redArg___closed__0));
v___x_185_ = ((lean_object*)(l_Lean_Compiler_LCNF_argToMono___redArg___closed__1));
v___x_186_ = lean_st_ref_get(v_a_181_);
lean_inc(v_fvarId_183_);
v___x_187_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_184_, v___x_185_, v___x_186_, v_fvarId_183_);
lean_dec(v___x_186_);
if (v___x_187_ == 0)
{
uint8_t v_tag_188_; 
v_tag_188_ = 0;
struct lean_results_1 _res = {v_arg_180_, v_tag_188_};
return _res;
}
else
{
lean_object* v___x_189_; uint8_t v_tag_190_; 
lean_dec_ref_known(v_arg_180_, 1);
v___x_189_ = lean_box(0);
v_tag_190_ = 0;
struct lean_results_1 _res = {v___x_189_, v_tag_190_};
return _res;
}
}
else
{
lean_object* v___x_191_; uint8_t v_tag_192_; 
lean_dec(v_arg_180_);
v___x_191_ = lean_box(0);
v_tag_192_ = 0;
struct lean_results_1 _res = {v___x_191_, v_tag_192_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_argToMono___redArg___boxed(lean_object* v_arg_193_, lean_object* v_a_194_, lean_object* v_a_195_){
_start:
{
lean_object* v_res_196_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_argToMono___redArg(v_arg_193_, v_a_194_);
v_res_196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_196_, 0, _res.v0);
}
lean_dec(v_a_194_);
return v_res_196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_argToMono(lean_object* v_arg_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
if (lean_obj_tag(v_arg_197_) == 1)
{
lean_object* v_fvarId_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; uint8_t v___x_208_; 
v_fvarId_204_ = lean_ctor_get(v_arg_197_, 0);
v___x_205_ = ((lean_object*)(l_Lean_Compiler_LCNF_argToMono___redArg___closed__0));
v___x_206_ = ((lean_object*)(l_Lean_Compiler_LCNF_argToMono___redArg___closed__1));
v___x_207_ = lean_st_ref_get(v_a_198_);
lean_inc(v_fvarId_204_);
v___x_208_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_205_, v___x_206_, v___x_207_, v_fvarId_204_);
lean_dec(v___x_207_);
if (v___x_208_ == 0)
{
uint8_t v_tag_209_; 
v_tag_209_ = 0;
struct lean_results_1 _res = {v_arg_197_, v_tag_209_};
return _res;
}
else
{
lean_object* v___x_210_; uint8_t v_tag_211_; 
lean_dec_ref_known(v_arg_197_, 1);
v___x_210_ = lean_box(0);
v_tag_211_ = 0;
struct lean_results_1 _res = {v___x_210_, v_tag_211_};
return _res;
}
}
else
{
lean_object* v___x_212_; uint8_t v_tag_213_; 
lean_dec(v_arg_197_);
v___x_212_ = lean_box(0);
v_tag_213_ = 0;
struct lean_results_1 _res = {v___x_212_, v_tag_213_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_argToMono___boxed(lean_object* v_arg_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_){
_start:
{
lean_object* v_res_221_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_argToMono(v_arg_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
lean_dec(v_a_217_);
lean_dec_ref(v_a_216_);
lean_dec(v_a_215_);
return v_res_221_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(lean_object* v_m_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_buckets_224_; lean_object* v___x_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v___x_228_; uint64_t v_fold_229_; uint64_t v___x_230_; uint64_t v___x_231_; uint64_t v___x_232_; size_t v___x_233_; size_t v___x_234_; size_t v___x_235_; size_t v___x_236_; size_t v___x_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v_buckets_224_ = lean_ctor_get(v_m_222_, 1);
v___x_225_ = lean_array_get_size(v_buckets_224_);
v___x_226_ = l_Lean_instHashableFVarId_hash(v_a_223_);
v___x_227_ = 32ULL;
v___x_228_ = lean_uint64_shift_right(v___x_226_, v___x_227_);
v_fold_229_ = lean_uint64_xor(v___x_226_, v___x_228_);
v___x_230_ = 16ULL;
v___x_231_ = lean_uint64_shift_right(v_fold_229_, v___x_230_);
v___x_232_ = lean_uint64_xor(v_fold_229_, v___x_231_);
v___x_233_ = lean_uint64_to_usize(v___x_232_);
v___x_234_ = lean_usize_of_nat(v___x_225_);
v___x_235_ = ((size_t)1ULL);
v___x_236_ = lean_usize_sub(v___x_234_, v___x_235_);
v___x_237_ = lean_usize_land(v___x_233_, v___x_236_);
v___x_238_ = lean_array_uget_borrowed(v_buckets_224_, v___x_237_);
v___x_239_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Param_toMono_spec__0_spec__0___redArg(v_a_223_, v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg___boxed(lean_object* v_m_240_, lean_object* v_a_241_){
_start:
{
uint8_t v_res_242_; lean_object* v_r_243_; 
v_res_242_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(v_m_240_, v_a_241_);
lean_dec(v_a_241_);
lean_dec_ref(v_m_240_);
v_r_243_ = lean_box(v_res_242_);
return v_r_243_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1___redArg(lean_object* v_as_244_, size_t v_sz_245_, size_t v_i_246_, lean_object* v_b_247_, lean_object* v___y_248_){
_start:
{
uint8_t v___x_250_; 
v___x_250_ = lean_usize_dec_lt(v_i_246_, v_sz_245_);
if (v___x_250_ == 0)
{
uint8_t v_tag_251_; 
v_tag_251_ = 0;
struct lean_results_1 _res = {v_b_247_, v_tag_251_};
return _res;
}
else
{
lean_object* v_fst_252_; lean_object* v_snd_253_; lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_294_; 
v_fst_252_ = lean_ctor_get(v_b_247_, 0);
v_snd_253_ = lean_ctor_get(v_b_247_, 1);
v_isSharedCheck_294_ = !lean_is_exclusive(v_b_247_);
if (v_isSharedCheck_294_ == 0)
{
v___x_255_ = v_b_247_;
v_isShared_256_ = v_isSharedCheck_294_;
goto v_resetjp_254_;
}
else
{
lean_inc(v_snd_253_);
lean_inc(v_fst_252_);
lean_dec(v_b_247_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_294_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
lean_object* v_monoArg_258_; lean_object* v_remainingType_259_; lean_object* v_a_268_; lean_object* v___y_270_; 
v_a_268_ = lean_array_uget_borrowed(v_as_244_, v_i_246_);
if (lean_obj_tag(v_fst_252_) == 1)
{
lean_object* v_val_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_293_; 
v_val_277_ = lean_ctor_get(v_fst_252_, 0);
v_isSharedCheck_293_ = !lean_is_exclusive(v_fst_252_);
if (v_isSharedCheck_293_ == 0)
{
v___x_279_ = v_fst_252_;
v_isShared_280_ = v_isSharedCheck_293_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_val_277_);
lean_dec(v_fst_252_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_293_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
if (lean_obj_tag(v_val_277_) == 7)
{
lean_object* v_binderType_281_; lean_object* v_body_282_; lean_object* v___x_284_; 
v_binderType_281_ = lean_ctor_get(v_val_277_, 1);
lean_inc_ref(v_binderType_281_);
v_body_282_ = lean_ctor_get(v_val_277_, 2);
lean_inc_ref(v_body_282_);
lean_dec_ref_known(v_val_277_, 3);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 0, v_body_282_);
v___x_284_ = v___x_279_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v_body_282_);
v___x_284_ = v_reuseFailAlloc_292_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
uint8_t v___x_285_; 
v___x_285_ = l_Lean_Expr_isErased(v_binderType_281_);
lean_dec_ref(v_binderType_281_);
if (v___x_285_ == 0)
{
if (lean_obj_tag(v_a_268_) == 1)
{
lean_object* v_fvarId_286_; lean_object* v___x_287_; uint8_t v___x_288_; 
v_fvarId_286_ = lean_ctor_get(v_a_268_, 0);
v___x_287_ = lean_st_ref_get(v___y_248_);
v___x_288_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(v___x_287_, v_fvarId_286_);
lean_dec(v___x_287_);
if (v___x_288_ == 0)
{
lean_inc_ref(v_a_268_);
v_monoArg_258_ = v_a_268_;
v_remainingType_259_ = v___x_284_;
goto v___jp_257_;
}
else
{
lean_object* v___x_289_; 
v___x_289_ = lean_box(0);
v_monoArg_258_ = v___x_289_;
v_remainingType_259_ = v___x_284_;
goto v___jp_257_;
}
}
else
{
lean_object* v___x_290_; 
v___x_290_ = lean_box(0);
v_monoArg_258_ = v___x_290_;
v_remainingType_259_ = v___x_284_;
goto v___jp_257_;
}
}
else
{
lean_object* v___x_291_; 
v___x_291_ = lean_box(0);
v_monoArg_258_ = v___x_291_;
v_remainingType_259_ = v___x_284_;
goto v___jp_257_;
}
}
}
else
{
lean_del_object(v___x_279_);
lean_dec(v_val_277_);
v___y_270_ = v___y_248_;
goto v___jp_269_;
}
}
}
else
{
lean_dec(v_fst_252_);
v___y_270_ = v___y_248_;
goto v___jp_269_;
}
v___jp_257_:
{
lean_object* v___x_260_; lean_object* v___x_262_; 
v___x_260_ = lean_array_push(v_snd_253_, v_monoArg_258_);
if (v_isShared_256_ == 0)
{
lean_ctor_set(v___x_255_, 1, v___x_260_);
lean_ctor_set(v___x_255_, 0, v_remainingType_259_);
v___x_262_ = v___x_255_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_remainingType_259_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v___x_260_);
v___x_262_ = v_reuseFailAlloc_267_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
size_t v___x_263_; size_t v___x_264_; 
v___x_263_ = ((size_t)1ULL);
v___x_264_ = lean_usize_add(v_i_246_, v___x_263_);
v_i_246_ = v___x_264_;
v_b_247_ = v___x_262_;
goto _start;
}
}
v___jp_269_:
{
lean_object* v___x_271_; 
v___x_271_ = lean_box(0);
if (lean_obj_tag(v_a_268_) == 1)
{
lean_object* v_fvarId_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v_fvarId_272_ = lean_ctor_get(v_a_268_, 0);
v___x_273_ = lean_st_ref_get(v___y_270_);
v___x_274_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(v___x_273_, v_fvarId_272_);
lean_dec(v___x_273_);
if (v___x_274_ == 0)
{
lean_inc_ref(v_a_268_);
v_monoArg_258_ = v_a_268_;
v_remainingType_259_ = v___x_271_;
goto v___jp_257_;
}
else
{
lean_object* v___x_275_; 
v___x_275_ = lean_box(0);
v_monoArg_258_ = v___x_275_;
v_remainingType_259_ = v___x_271_;
goto v___jp_257_;
}
}
else
{
lean_object* v___x_276_; 
v___x_276_ = lean_box(0);
v_monoArg_258_ = v___x_276_;
v_remainingType_259_ = v___x_271_;
goto v___jp_257_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1___redArg___boxed(lean_object* v_as_295_, lean_object* v_sz_296_, lean_object* v_i_297_, lean_object* v_b_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
size_t v_sz_boxed_301_; size_t v_i_boxed_302_; lean_object* v_res_303_; 
v_sz_boxed_301_ = lean_unbox_usize(v_sz_296_);
lean_dec(v_sz_296_);
v_i_boxed_302_ = lean_unbox_usize(v_i_297_);
lean_dec(v_i_297_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1___redArg(v_as_295_, v_sz_boxed_301_, v_i_boxed_302_, v_b_298_, v___y_299_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_299_);
lean_dec_ref(v_as_295_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_argsToMonoWithFnType(lean_object* v_args_304_, lean_object* v_type_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_){
_start:
{
lean_object* v_remainingType_312_; lean_object* v___x_313_; lean_object* v_result_314_; lean_object* v___x_315_; size_t v_sz_316_; size_t v___x_317_; lean_object* v___y_318_; uint8_t v___y_319_; 
v_remainingType_312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_remainingType_312_, 0, v_type_305_);
v___x_313_ = lean_array_get_size(v_args_304_);
v_result_314_ = lean_mk_empty_array_with_capacity(v___x_313_);
v___x_315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_315_, 0, v_remainingType_312_);
lean_ctor_set(v___x_315_, 1, v_result_314_);
v_sz_316_ = lean_array_size(v_args_304_);
v___x_317_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1___redArg(v_args_304_, v_sz_316_, v___x_317_, v___x_315_, v_a_306_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
if (v___y_319_ == 0)
{
lean_object* v_snd_320_; uint8_t v_tag_321_; 
v_snd_320_ = lean_ctor_get(v___y_318_, 1);
lean_inc(v_snd_320_);
lean_dec(v___y_318_);
v_tag_321_ = 0;
struct lean_results_1 _res = {v_snd_320_, v_tag_321_};
return _res;
}
else
{
uint8_t v_tag_322_; 
v_tag_322_ = 1;
struct lean_results_1 _res = {v___y_318_, v_tag_322_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_argsToMonoWithFnType___boxed(lean_object* v_args_323_, lean_object* v_type_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_){
_start:
{
lean_object* v_res_331_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_argsToMonoWithFnType(v_args_323_, v_type_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_, v_a_329_);
v_res_331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_331_, 0, _res.v0);
}
lean_dec(v_a_329_);
lean_dec_ref(v_a_328_);
lean_dec(v_a_327_);
lean_dec_ref(v_a_326_);
lean_dec(v_a_325_);
lean_dec_ref(v_args_323_);
return v_res_331_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0(lean_object* v_00_u03b2_332_, lean_object* v_m_333_, lean_object* v_a_334_){
_start:
{
uint8_t v___x_335_; 
v___x_335_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(v_m_333_, v_a_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___boxed(lean_object* v_00_u03b2_336_, lean_object* v_m_337_, lean_object* v_a_338_){
_start:
{
uint8_t v_res_339_; lean_object* v_r_340_; 
v_res_339_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0(v_00_u03b2_336_, v_m_337_, v_a_338_);
lean_dec(v_a_338_);
lean_dec_ref(v_m_337_);
v_r_340_ = lean_box(v_res_339_);
return v_r_340_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1(lean_object* v_as_341_, size_t v_sz_342_, size_t v_i_343_, lean_object* v_b_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1___redArg(v_as_341_, v_sz_342_, v_i_343_, v_b_344_, v___y_345_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1___boxed(lean_object* v_as_353_, lean_object* v_sz_354_, lean_object* v_i_355_, lean_object* v_b_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
size_t v_sz_boxed_363_; size_t v_i_boxed_364_; lean_object* v_res_365_; 
v_sz_boxed_363_ = lean_unbox_usize(v_sz_354_);
lean_dec(v_sz_354_);
v_i_boxed_364_ = lean_unbox_usize(v_i_355_);
lean_dec(v_i_355_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__1(v_as_353_, v_sz_boxed_363_, v_i_boxed_364_, v_b_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
lean_dec_ref(v_as_353_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__0___redArg(lean_object* v_a_366_, lean_object* v_b_367_){
_start:
{
lean_object* v_array_368_; lean_object* v_start_369_; lean_object* v_stop_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_383_; 
v_array_368_ = lean_ctor_get(v_a_366_, 0);
v_start_369_ = lean_ctor_get(v_a_366_, 1);
v_stop_370_ = lean_ctor_get(v_a_366_, 2);
v_isSharedCheck_383_ = !lean_is_exclusive(v_a_366_);
if (v_isSharedCheck_383_ == 0)
{
v___x_372_ = v_a_366_;
v_isShared_373_ = v_isSharedCheck_383_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_stop_370_);
lean_inc(v_start_369_);
lean_inc(v_array_368_);
lean_dec(v_a_366_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_383_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
uint8_t v___x_374_; 
v___x_374_ = lean_nat_dec_lt(v_start_369_, v_stop_370_);
if (v___x_374_ == 0)
{
lean_del_object(v___x_372_);
lean_dec(v_stop_370_);
lean_dec(v_start_369_);
lean_dec_ref(v_array_368_);
return v_b_367_;
}
else
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_378_; 
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_nat_add(v_start_369_, v___x_375_);
lean_inc_ref(v_array_368_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 1, v___x_376_);
v___x_378_ = v___x_372_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v_array_368_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_382_, 2, v_stop_370_);
v___x_378_ = v_reuseFailAlloc_382_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = lean_array_fget(v_array_368_, v_start_369_);
lean_dec(v_start_369_);
lean_dec_ref(v_array_368_);
v___x_380_ = lean_array_push(v_b_367_, v___x_379_);
v_a_366_ = v___x_378_;
v_b_367_ = v___x_380_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg(size_t v_sz_384_, size_t v_i_385_, lean_object* v_bs_386_, lean_object* v___y_387_){
_start:
{
uint8_t v___x_389_; 
v___x_389_ = lean_usize_dec_lt(v_i_385_, v_sz_384_);
if (v___x_389_ == 0)
{
uint8_t v_tag_390_; 
v_tag_390_ = 0;
struct lean_results_1 _res = {v_bs_386_, v_tag_390_};
return _res;
}
else
{
lean_object* v_v_391_; lean_object* v___x_392_; lean_object* v_bs_x27_393_; lean_object* v_a_395_; 
v_v_391_ = lean_array_uget(v_bs_386_, v_i_385_);
v___x_392_ = lean_unsigned_to_nat(0u);
v_bs_x27_393_ = lean_array_uset(v_bs_386_, v_i_385_, v___x_392_);
if (lean_obj_tag(v_v_391_) == 1)
{
lean_object* v_fvarId_401_; lean_object* v___x_402_; uint8_t v___x_403_; 
v_fvarId_401_ = lean_ctor_get(v_v_391_, 0);
v___x_402_ = lean_st_ref_get(v___y_387_);
v___x_403_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(v___x_402_, v_fvarId_401_);
lean_dec(v___x_402_);
if (v___x_403_ == 0)
{
v_a_395_ = v_v_391_;
goto v___jp_394_;
}
else
{
lean_object* v___x_404_; 
lean_dec_ref_known(v_v_391_, 1);
v___x_404_ = lean_box(0);
v_a_395_ = v___x_404_;
goto v___jp_394_;
}
}
else
{
lean_object* v___x_405_; 
lean_dec(v_v_391_);
v___x_405_ = lean_box(0);
v_a_395_ = v___x_405_;
goto v___jp_394_;
}
v___jp_394_:
{
size_t v___x_396_; size_t v___x_397_; lean_object* v___x_398_; 
v___x_396_ = ((size_t)1ULL);
v___x_397_ = lean_usize_add(v_i_385_, v___x_396_);
v___x_398_ = lean_array_uset(v_bs_x27_393_, v_i_385_, v_a_395_);
v_i_385_ = v___x_397_;
v_bs_386_ = v___x_398_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg___boxed(lean_object* v_sz_406_, lean_object* v_i_407_, lean_object* v_bs_408_, lean_object* v___y_409_, lean_object* v___y_410_){
_start:
{
size_t v_sz_boxed_411_; size_t v_i_boxed_412_; lean_object* v_res_413_; 
v_sz_boxed_411_ = lean_unbox_usize(v_sz_406_);
lean_dec(v_sz_406_);
v_i_boxed_412_ = lean_unbox_usize(v_i_407_);
lean_dec(v_i_407_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg(v_sz_boxed_411_, v_i_boxed_412_, v_bs_408_, v___y_409_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
lean_dec(v___y_409_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ctorAppToMono(lean_object* v_ctorInfo_416_, lean_object* v_args_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_){
_start:
{
lean_object* v_toConstantVal_424_; lean_object* v_numParams_425_; lean_object* v___x_426_; lean_object* v_argsNewParams_427_; lean_object* v_lower_429_; lean_object* v_upper_430_; lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v_toConstantVal_424_ = lean_ctor_get(v_ctorInfo_416_, 0);
lean_inc_ref(v_toConstantVal_424_);
v_numParams_425_ = lean_ctor_get(v_ctorInfo_416_, 3);
lean_inc_n(v_numParams_425_, 2);
lean_dec_ref(v_ctorInfo_416_);
v___x_426_ = lean_box(0);
v_argsNewParams_427_ = lean_mk_array(v_numParams_425_, v___x_426_);
v___x_452_ = lean_unsigned_to_nat(0u);
v___x_453_ = lean_array_get_size(v_args_417_);
v___x_454_ = lean_nat_dec_le(v_numParams_425_, v___x_452_);
if (v___x_454_ == 0)
{
v_lower_429_ = v_numParams_425_;
v_upper_430_ = v___x_453_;
goto v___jp_428_;
}
else
{
lean_dec(v_numParams_425_);
v_lower_429_ = v___x_452_;
v_upper_430_ = v___x_453_;
goto v___jp_428_;
}
v___jp_428_:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; size_t v_sz_434_; size_t v___x_435_; lean_object* v___y_436_; uint8_t v___y_437_; 
v___x_431_ = l_Array_toSubarray___redArg(v_args_417_, v_lower_429_, v_upper_430_);
v___x_432_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorAppToMono___closed__0));
v___x_433_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__0___redArg(v___x_431_, v___x_432_);
v_sz_434_ = lean_array_size(v___x_433_);
v___x_435_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg(v_sz_434_, v___x_435_, v___x_433_, v_a_418_);
v___y_436_ = _res.v0;
v___y_437_ = _res.v1;
}
if (v___y_437_ == 0)
{
lean_object* v_name_438_; lean_object* v___x_440_; uint8_t v_isShared_441_; uint8_t v_isSharedCheck_448_; 
v_name_438_ = lean_ctor_get(v_toConstantVal_424_, 0);
v_isSharedCheck_448_ = !lean_is_exclusive(v_toConstantVal_424_);
if (v_isSharedCheck_448_ == 0)
{
lean_object* v_unused_449_; lean_object* v_unused_450_; 
v_unused_449_ = lean_ctor_get(v_toConstantVal_424_, 2);
lean_dec(v_unused_449_);
v_unused_450_ = lean_ctor_get(v_toConstantVal_424_, 1);
lean_dec(v_unused_450_);
v___x_440_ = v_toConstantVal_424_;
v_isShared_441_ = v_isSharedCheck_448_;
goto v_resetjp_439_;
}
else
{
lean_inc(v_name_438_);
lean_dec(v_toConstantVal_424_);
v___x_440_ = lean_box(0);
v_isShared_441_ = v_isSharedCheck_448_;
goto v_resetjp_439_;
}
v_resetjp_439_:
{
lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_445_; 
v___x_442_ = l_Array_append___redArg(v_argsNewParams_427_, v___y_436_);
lean_dec(v___y_436_);
v___x_443_ = lean_box(0);
if (v_isShared_441_ == 0)
{
lean_ctor_set_tag(v___x_440_, 3);
lean_ctor_set(v___x_440_, 2, v___x_442_);
lean_ctor_set(v___x_440_, 1, v___x_443_);
v___x_445_ = v___x_440_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v_name_438_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v___x_443_);
lean_ctor_set(v_reuseFailAlloc_447_, 2, v___x_442_);
v___x_445_ = v_reuseFailAlloc_447_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
uint8_t v_tag_446_; 
v_tag_446_ = 0;
struct lean_results_1 _res = {v___x_445_, v_tag_446_};
return _res;
}
}
}
else
{
uint8_t v_tag_451_; 
lean_dec_ref(v_argsNewParams_427_);
lean_dec_ref(v_toConstantVal_424_);
v_tag_451_ = 1;
struct lean_results_1 _res = {v___y_436_, v_tag_451_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ctorAppToMono___boxed(lean_object* v_ctorInfo_455_, lean_object* v_args_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ctorAppToMono(v_ctorInfo_455_, v_args_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_);
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__0(lean_object* v_inst_464_, lean_object* v_R_465_, lean_object* v_a_466_, lean_object* v_b_467_){
_start:
{
lean_object* v___x_468_; 
v___x_468_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__0___redArg(v_a_466_, v_b_467_);
return v___x_468_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1(size_t v_sz_469_, size_t v_i_470_, lean_object* v_bs_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg(v_sz_469_, v_i_470_, v_bs_471_, v___y_472_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___boxed(lean_object* v_sz_480_, lean_object* v_i_481_, lean_object* v_bs_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_){
_start:
{
size_t v_sz_boxed_489_; size_t v_i_boxed_490_; lean_object* v_res_491_; 
v_sz_boxed_489_ = lean_unbox_usize(v_sz_480_);
lean_dec(v_sz_480_);
v_i_boxed_490_ = lean_unbox_usize(v_i_481_);
lean_dec(v_i_481_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1(v_sz_boxed_489_, v_i_boxed_490_, v_bs_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
v_res_491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_491_, 0, _res.v0);
}
lean_dec(v___y_487_);
lean_dec_ref(v___y_486_);
lean_dec(v___y_485_);
lean_dec_ref(v___y_484_);
lean_dec(v___y_483_);
return v_res_491_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0(void){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_instMonadEIO___redArg();
return v___x_492_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__5(void){
_start:
{
lean_object* v___x_497_; 
v___x_497_ = l_Lean_Compiler_LCNF_instInhabitedLetValue_default___redArg();
return v___x_497_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0(lean_object* v_msg_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v_toApplicative_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_569_; 
v___x_505_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0, &l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0);
v___x_506_ = l_StateRefT_x27_instMonad___redArg(v___x_505_);
v_toApplicative_507_ = lean_ctor_get(v___x_506_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v___x_506_);
if (v_isSharedCheck_569_ == 0)
{
lean_object* v_unused_570_; 
v_unused_570_ = lean_ctor_get(v___x_506_, 1);
lean_dec(v_unused_570_);
v___x_509_ = v___x_506_;
v_isShared_510_ = v_isSharedCheck_569_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_toApplicative_507_);
lean_dec(v___x_506_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_569_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v_toFunctor_511_; lean_object* v_toSeq_512_; lean_object* v_toSeqLeft_513_; lean_object* v_toSeqRight_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_567_; 
v_toFunctor_511_ = lean_ctor_get(v_toApplicative_507_, 0);
v_toSeq_512_ = lean_ctor_get(v_toApplicative_507_, 2);
v_toSeqLeft_513_ = lean_ctor_get(v_toApplicative_507_, 3);
v_toSeqRight_514_ = lean_ctor_get(v_toApplicative_507_, 4);
v_isSharedCheck_567_ = !lean_is_exclusive(v_toApplicative_507_);
if (v_isSharedCheck_567_ == 0)
{
lean_object* v_unused_568_; 
v_unused_568_ = lean_ctor_get(v_toApplicative_507_, 1);
lean_dec(v_unused_568_);
v___x_516_ = v_toApplicative_507_;
v_isShared_517_ = v_isSharedCheck_567_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_toSeqRight_514_);
lean_inc(v_toSeqLeft_513_);
lean_inc(v_toSeq_512_);
lean_inc(v_toFunctor_511_);
lean_dec(v_toApplicative_507_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_567_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___f_518_; lean_object* v___f_519_; lean_object* v___f_520_; lean_object* v___f_521_; lean_object* v___x_522_; lean_object* v___f_523_; lean_object* v___f_524_; lean_object* v___f_525_; lean_object* v___x_527_; 
v___f_518_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__1));
v___f_519_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__2));
lean_inc_ref(v_toFunctor_511_);
v___f_520_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_520_, 0, v_toFunctor_511_);
v___f_521_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_521_, 0, v_toFunctor_511_);
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v___f_520_);
lean_ctor_set(v___x_522_, 1, v___f_521_);
v___f_523_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_523_, 0, v_toSeqRight_514_);
v___f_524_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_524_, 0, v_toSeqLeft_513_);
v___f_525_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_525_, 0, v_toSeq_512_);
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 4, v___f_523_);
lean_ctor_set(v___x_516_, 3, v___f_524_);
lean_ctor_set(v___x_516_, 2, v___f_525_);
lean_ctor_set(v___x_516_, 1, v___f_518_);
lean_ctor_set(v___x_516_, 0, v___x_522_);
v___x_527_ = v___x_516_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v___f_518_);
lean_ctor_set(v_reuseFailAlloc_566_, 2, v___f_525_);
lean_ctor_set(v_reuseFailAlloc_566_, 3, v___f_524_);
lean_ctor_set(v_reuseFailAlloc_566_, 4, v___f_523_);
v___x_527_ = v_reuseFailAlloc_566_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
lean_object* v___x_529_; 
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 1, v___f_519_);
lean_ctor_set(v___x_509_, 0, v___x_527_);
v___x_529_ = v___x_509_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_565_, 1, v___f_519_);
v___x_529_ = v_reuseFailAlloc_565_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v___x_530_; lean_object* v_toApplicative_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_563_; 
v___x_530_ = l_StateRefT_x27_instMonad___redArg(v___x_529_);
v_toApplicative_531_ = lean_ctor_get(v___x_530_, 0);
v_isSharedCheck_563_ = !lean_is_exclusive(v___x_530_);
if (v_isSharedCheck_563_ == 0)
{
lean_object* v_unused_564_; 
v_unused_564_ = lean_ctor_get(v___x_530_, 1);
lean_dec(v_unused_564_);
v___x_533_ = v___x_530_;
v_isShared_534_ = v_isSharedCheck_563_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_toApplicative_531_);
lean_dec(v___x_530_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_563_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v_toFunctor_535_; lean_object* v_toSeq_536_; lean_object* v_toSeqLeft_537_; lean_object* v_toSeqRight_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_561_; 
v_toFunctor_535_ = lean_ctor_get(v_toApplicative_531_, 0);
v_toSeq_536_ = lean_ctor_get(v_toApplicative_531_, 2);
v_toSeqLeft_537_ = lean_ctor_get(v_toApplicative_531_, 3);
v_toSeqRight_538_ = lean_ctor_get(v_toApplicative_531_, 4);
v_isSharedCheck_561_ = !lean_is_exclusive(v_toApplicative_531_);
if (v_isSharedCheck_561_ == 0)
{
lean_object* v_unused_562_; 
v_unused_562_ = lean_ctor_get(v_toApplicative_531_, 1);
lean_dec(v_unused_562_);
v___x_540_ = v_toApplicative_531_;
v_isShared_541_ = v_isSharedCheck_561_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_toSeqRight_538_);
lean_inc(v_toSeqLeft_537_);
lean_inc(v_toSeq_536_);
lean_inc(v_toFunctor_535_);
lean_dec(v_toApplicative_531_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_561_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v___f_542_; lean_object* v___f_543_; lean_object* v___f_544_; lean_object* v___f_545_; lean_object* v___x_546_; lean_object* v___f_547_; lean_object* v___f_548_; lean_object* v___f_549_; lean_object* v___x_551_; 
v___f_542_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__3));
v___f_543_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__4));
lean_inc_ref(v_toFunctor_535_);
v___f_544_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_544_, 0, v_toFunctor_535_);
v___f_545_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_545_, 0, v_toFunctor_535_);
v___x_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_546_, 0, v___f_544_);
lean_ctor_set(v___x_546_, 1, v___f_545_);
v___f_547_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_547_, 0, v_toSeqRight_538_);
v___f_548_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_548_, 0, v_toSeqLeft_537_);
v___f_549_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_549_, 0, v_toSeq_536_);
if (v_isShared_541_ == 0)
{
lean_ctor_set(v___x_540_, 4, v___f_547_);
lean_ctor_set(v___x_540_, 3, v___f_548_);
lean_ctor_set(v___x_540_, 2, v___f_549_);
lean_ctor_set(v___x_540_, 1, v___f_542_);
lean_ctor_set(v___x_540_, 0, v___x_546_);
v___x_551_ = v___x_540_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_546_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v___f_542_);
lean_ctor_set(v_reuseFailAlloc_560_, 2, v___f_549_);
lean_ctor_set(v_reuseFailAlloc_560_, 3, v___f_548_);
lean_ctor_set(v_reuseFailAlloc_560_, 4, v___f_547_);
v___x_551_ = v_reuseFailAlloc_560_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
lean_object* v___x_553_; 
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 1, v___f_543_);
lean_ctor_set(v___x_533_, 0, v___x_551_);
v___x_553_ = v___x_533_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v___x_551_);
lean_ctor_set(v_reuseFailAlloc_559_, 1, v___f_543_);
v___x_553_ = v_reuseFailAlloc_559_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_5257__overap_557_; lean_object* v___x_558_; 
v___x_554_ = l_StateRefT_x27_instMonad___redArg(v___x_553_);
v___x_555_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__5, &l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__5_once, _init_l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__5);
v___x_556_ = l_instInhabitedOfMonad___redArg(v___x_554_, v___x_555_);
v___x_5257__overap_557_ = lean_panic_fn_borrowed(v___x_556_, v_msg_498_);
lean_dec(v___x_556_);
lean_inc(v___y_503_);
lean_inc_ref(v___y_502_);
lean_inc(v___y_501_);
lean_inc_ref(v___y_500_);
lean_inc(v___y_499_);
v___x_558_ = lean_apply_6(v___x_5257__overap_557_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_558_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_558_);
lean_dec_ref(v___x_558_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___boxed(lean_object* v_msg_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
lean_object* v_res_578_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0(v_msg_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
v_res_578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_578_, 0, _res.v0);
}
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
lean_dec(v___y_574_);
lean_dec_ref(v___y_573_);
lean_dec(v___y_572_);
return v_res_578_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1___redArg(lean_object* v_upperBound_579_, lean_object* v_args_580_, lean_object* v_a_581_, lean_object* v_b_582_, lean_object* v___y_583_){
_start:
{
lean_object* v_a_586_; uint8_t v___x_592_; 
v___x_592_ = lean_nat_dec_lt(v_a_581_, v_upperBound_579_);
if (v___x_592_ == 0)
{
uint8_t v_tag_593_; 
lean_dec(v_a_581_);
v_tag_593_ = 0;
struct lean_results_1 _res = {v_b_582_, v_tag_593_};
return _res;
}
else
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = lean_box(0);
v___x_595_ = lean_array_get_borrowed(v___x_594_, v_args_580_, v_a_581_);
if (lean_obj_tag(v___x_595_) == 1)
{
lean_object* v_fvarId_596_; lean_object* v___x_597_; uint8_t v___x_598_; 
v_fvarId_596_ = lean_ctor_get(v___x_595_, 0);
v___x_597_ = lean_st_ref_get(v___y_583_);
v___x_598_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(v___x_597_, v_fvarId_596_);
lean_dec(v___x_597_);
if (v___x_598_ == 0)
{
lean_inc_ref(v___x_595_);
v_a_586_ = v___x_595_;
goto v___jp_585_;
}
else
{
v_a_586_ = v___x_594_;
goto v___jp_585_;
}
}
else
{
v_a_586_ = v___x_594_;
goto v___jp_585_;
}
}
v___jp_585_:
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; 
v___x_587_ = lean_array_push(v_b_582_, v_a_586_);
v___x_588_ = lean_unsigned_to_nat(1u);
v___x_589_ = lean_nat_add(v_a_581_, v___x_588_);
lean_dec(v_a_581_);
v_a_581_ = v___x_589_;
v_b_582_ = v___x_587_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1___redArg___boxed(lean_object* v_upperBound_599_, lean_object* v_args_600_, lean_object* v_a_601_, lean_object* v_b_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
lean_object* v_res_605_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1___redArg(v_upperBound_599_, v_args_600_, v_a_601_, v_b_602_, v___y_603_);
v_res_605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_605_, 0, _res.v0);
}
lean_dec(v___y_603_);
lean_dec_ref(v_args_600_);
lean_dec(v_upperBound_599_);
return v_res_605_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_LetValue_toMono___closed__13(void){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_627_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_628_ = lean_unsigned_to_nat(6u);
v___x_629_ = lean_unsigned_to_nat(83u);
v___x_630_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__11));
v___x_631_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_632_ = l_mkPanicMessageWithDecl(v___x_631_, v___x_630_, v___x_629_, v___x_628_, v___x_627_);
return v___x_632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetValue_toMono(lean_object* v_e_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_){
_start:
{
switch(lean_obj_tag(v_e_637_))
{
case 2:
{
lean_object* v_typeName_644_; lean_object* v_idx_645_; lean_object* v_struct_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
v_typeName_644_ = lean_ctor_get(v_e_637_, 0);
v_idx_645_ = lean_ctor_get(v_e_637_, 1);
v_struct_646_ = lean_ctor_get(v_e_637_, 2);
v___x_647_ = lean_st_ref_get(v_a_638_);
v___x_648_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(v___x_647_, v_struct_646_);
lean_dec(v___x_647_);
if (v___x_648_ == 0)
{
lean_object* v___y_649_; uint8_t v___y_650_; 
lean_inc(v_typeName_644_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialStructure_x3f(v_typeName_644_, v_a_641_, v_a_642_);
v___y_649_ = _res.v0;
v___y_650_ = _res.v1;
}
if (v___y_650_ == 0)
{
if (lean_obj_tag(v___y_649_) == 1)
{
lean_object* v_val_651_; lean_object* v_fieldIdx_652_; uint8_t v___x_653_; 
lean_inc(v_struct_646_);
lean_inc(v_idx_645_);
lean_dec_ref_known(v_e_637_, 3);
v_val_651_ = lean_ctor_get(v___y_649_, 0);
lean_inc(v_val_651_);
lean_dec_ref_known(v___y_649_, 1);
v_fieldIdx_652_ = lean_ctor_get(v_val_651_, 2);
lean_inc(v_fieldIdx_652_);
lean_dec(v_val_651_);
v___x_653_ = lean_nat_dec_eq(v_fieldIdx_652_, v_idx_645_);
lean_dec(v_idx_645_);
lean_dec(v_fieldIdx_652_);
if (v___x_653_ == 0)
{
lean_object* v___x_654_; uint8_t v_tag_655_; 
lean_dec(v_struct_646_);
v___x_654_ = lean_box(1);
v_tag_655_ = 0;
struct lean_results_1 _res = {v___x_654_, v_tag_655_};
return _res;
}
else
{
lean_object* v___x_656_; lean_object* v___x_657_; uint8_t v_tag_658_; 
v___x_656_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorAppToMono___closed__0));
v___x_657_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_657_, 0, v_struct_646_);
lean_ctor_set(v___x_657_, 1, v___x_656_);
v_tag_658_ = 0;
struct lean_results_1 _res = {v___x_657_, v_tag_658_};
return _res;
}
}
else
{
uint8_t v_tag_659_; 
lean_dec(v___y_649_);
v_tag_659_ = 0;
struct lean_results_1 _res = {v_e_637_, v_tag_659_};
return _res;
}
}
else
{
uint8_t v_tag_660_; 
lean_dec_ref_known(v_e_637_, 3);
v_tag_660_ = 1;
struct lean_results_1 _res = {v___y_649_, v_tag_660_};
return _res;
}
}
else
{
lean_object* v___x_661_; uint8_t v_tag_662_; 
lean_dec_ref_known(v_e_637_, 3);
v___x_661_ = lean_box(1);
v_tag_662_ = 0;
struct lean_results_1 _res = {v___x_661_, v_tag_662_};
return _res;
}
}
case 3:
{
lean_object* v_declName_663_; lean_object* v_args_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_748_; 
v_declName_663_ = lean_ctor_get(v_e_637_, 0);
v_args_664_ = lean_ctor_get(v_e_637_, 2);
v_isSharedCheck_748_ = !lean_is_exclusive(v_e_637_);
if (v_isSharedCheck_748_ == 0)
{
lean_object* v_unused_749_; 
v_unused_749_ = lean_ctor_get(v_e_637_, 1);
lean_dec(v_unused_749_);
v___x_666_ = v_e_637_;
v_isShared_667_ = v_isSharedCheck_748_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_args_664_);
lean_inc(v_declName_663_);
lean_dec(v_e_637_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_748_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v_args_669_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___x_695_; uint8_t v___x_696_; 
v___x_695_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__2));
v___x_696_ = lean_name_eq(v_declName_663_, v___x_695_);
if (v___x_696_ == 0)
{
lean_object* v___x_697_; uint8_t v___x_698_; 
v___x_697_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__4));
v___x_698_ = lean_name_eq(v_declName_663_, v___x_697_);
if (v___x_698_ == 0)
{
lean_object* v___x_699_; uint8_t v___x_700_; 
v___x_699_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__7));
v___x_700_ = lean_name_eq(v_declName_663_, v___x_699_);
if (v___x_700_ == 0)
{
lean_object* v___x_701_; uint8_t v___x_702_; 
v___x_701_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__9));
v___x_702_ = lean_name_eq(v_declName_663_, v___x_701_);
if (v___x_702_ == 0)
{
lean_object* v___x_703_; lean_object* v_env_704_; lean_object* v___x_705_; 
v___x_703_ = lean_st_ref_get(v_a_642_);
v_env_704_ = lean_ctor_get(v___x_703_, 0);
lean_inc_ref(v_env_704_);
lean_dec(v___x_703_);
v___x_705_ = l_Lean_Environment_find_x3f(v_env_704_, v_declName_663_, v___x_702_);
lean_dec_ref(v_env_704_);
if (lean_obj_tag(v___x_705_) == 1)
{
lean_object* v_val_706_; 
v_val_706_ = lean_ctor_get(v___x_705_, 0);
lean_inc(v_val_706_);
lean_dec_ref_known(v___x_705_, 1);
if (lean_obj_tag(v_val_706_) == 6)
{
lean_object* v_val_707_; lean_object* v_induct_708_; lean_object* v_numParams_709_; lean_object* v___y_710_; uint8_t v___y_711_; 
lean_del_object(v___x_666_);
lean_dec(v_declName_663_);
v_val_707_ = lean_ctor_get(v_val_706_, 0);
lean_inc_ref(v_val_707_);
lean_dec_ref_known(v_val_706_, 1);
v_induct_708_ = lean_ctor_get(v_val_707_, 1);
v_numParams_709_ = lean_ctor_get(v_val_707_, 3);
lean_inc(v_induct_708_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialStructure_x3f(v_induct_708_, v_a_641_, v_a_642_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
if (lean_obj_tag(v___y_710_) == 1)
{
lean_object* v_val_712_; lean_object* v_fieldIdx_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
lean_inc(v_numParams_709_);
lean_dec_ref(v_val_707_);
v_val_712_ = lean_ctor_get(v___y_710_, 0);
lean_inc(v_val_712_);
lean_dec_ref_known(v___y_710_, 1);
v_fieldIdx_713_ = lean_ctor_get(v_val_712_, 2);
lean_inc(v_fieldIdx_713_);
lean_dec(v_val_712_);
v___x_714_ = lean_box(0);
v___x_715_ = lean_nat_add(v_numParams_709_, v_fieldIdx_713_);
lean_dec(v_fieldIdx_713_);
lean_dec(v_numParams_709_);
v___x_716_ = lean_array_get(v___x_714_, v_args_664_, v___x_715_);
lean_dec(v___x_715_);
lean_dec_ref(v_args_664_);
v___x_717_ = l_Lean_Compiler_LCNF_Arg_toLetValue___redArg(v___x_716_);
lean_dec(v___x_716_);
v_e_637_ = v___x_717_;
goto _start;
}
else
{
lean_dec(v___y_710_);
return l_Lean_Compiler_LCNF_ctorAppToMono(v_val_707_, v_args_664_, v_a_638_, v_a_639_, v_a_640_, v_a_641_, v_a_642_);
}
}
else
{
uint8_t v_tag_722_; 
lean_dec_ref(v_val_707_);
lean_dec_ref(v_args_664_);
v_tag_722_ = 1;
struct lean_results_1 _res = {v___y_710_, v_tag_722_};
return _res;
}
}
else
{
lean_dec(v_val_706_);
v___y_676_ = v_a_638_;
v___y_677_ = v_a_639_;
v___y_678_ = v_a_640_;
v___y_679_ = v_a_641_;
v___y_680_ = v_a_642_;
goto v___jp_675_;
}
}
else
{
lean_dec(v___x_705_);
v___y_676_ = v_a_638_;
v___y_677_ = v_a_639_;
v___y_678_ = v_a_640_;
v___y_679_ = v_a_641_;
v___y_680_ = v_a_642_;
goto v___jp_675_;
}
}
else
{
lean_object* v___x_723_; 
lean_del_object(v___x_666_);
lean_dec_ref(v_args_664_);
lean_dec(v_declName_663_);
v___x_723_ = lean_obj_once(&l_Lean_Compiler_LCNF_LetValue_toMono___closed__13, &l_Lean_Compiler_LCNF_LetValue_toMono___closed__13_once, _init_l_Lean_Compiler_LCNF_LetValue_toMono___closed__13);
return l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0(v___x_723_, v_a_638_, v_a_639_, v_a_640_, v_a_641_, v_a_642_);
}
}
else
{
lean_object* v___x_726_; uint8_t v_tag_727_; 
lean_del_object(v___x_666_);
lean_dec_ref(v_args_664_);
lean_dec(v_declName_663_);
v___x_726_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__15));
v_tag_727_ = 0;
struct lean_results_1 _res = {v___x_726_, v_tag_727_};
return _res;
}
}
else
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
lean_del_object(v___x_666_);
lean_dec(v_declName_663_);
v___x_728_ = lean_box(0);
v___x_729_ = lean_unsigned_to_nat(2u);
v___x_730_ = lean_array_get_borrowed(v___x_728_, v_args_664_, v___x_729_);
if (lean_obj_tag(v___x_730_) == 1)
{
lean_object* v_fvarId_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v_extraArgs_735_; lean_object* v___y_736_; uint8_t v___y_737_; 
v_fvarId_731_ = lean_ctor_get(v___x_730_, 0);
lean_inc(v_fvarId_731_);
v___x_732_ = lean_array_get_size(v_args_664_);
v___x_733_ = lean_unsigned_to_nat(3u);
v___x_734_ = lean_nat_sub(v___x_732_, v___x_733_);
v_extraArgs_735_ = lean_mk_empty_array_with_capacity(v___x_734_);
lean_dec(v___x_734_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1___redArg(v___x_732_, v_args_664_, v___x_733_, v_extraArgs_735_, v_a_638_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
lean_dec_ref(v_args_664_);
if (v___y_737_ == 0)
{
lean_object* v___x_738_; uint8_t v_tag_739_; 
v___x_738_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_738_, 0, v_fvarId_731_);
lean_ctor_set(v___x_738_, 1, v___y_736_);
v_tag_739_ = 0;
struct lean_results_1 _res = {v___x_738_, v_tag_739_};
return _res;
}
else
{
uint8_t v_tag_740_; 
lean_dec(v_fvarId_731_);
v_tag_740_ = 1;
struct lean_results_1 _res = {v___y_736_, v_tag_740_};
return _res;
}
}
else
{
lean_object* v___x_741_; uint8_t v_tag_742_; 
lean_dec_ref(v_args_664_);
v___x_741_ = lean_box(1);
v_tag_742_ = 0;
struct lean_results_1 _res = {v___x_741_, v_tag_742_};
return _res;
}
}
}
else
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v_tag_747_; 
lean_del_object(v___x_666_);
lean_dec(v_declName_663_);
v___x_743_ = lean_box(0);
v___x_744_ = lean_unsigned_to_nat(2u);
v___x_745_ = lean_array_get(v___x_743_, v_args_664_, v___x_744_);
lean_dec_ref(v_args_664_);
v___x_746_ = l_Lean_Compiler_LCNF_Arg_toLetValue___redArg(v___x_745_);
lean_dec(v___x_745_);
v_tag_747_ = 0;
struct lean_results_1 _res = {v___x_746_, v_tag_747_};
return _res;
}
v___jp_668_:
{
lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_670_ = lean_box(0);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 2, v_args_669_);
lean_ctor_set(v___x_666_, 1, v___x_670_);
v___x_672_ = v___x_666_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_declName_663_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_674_, 2, v_args_669_);
v___x_672_ = v_reuseFailAlloc_674_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
uint8_t v_tag_673_; 
v_tag_673_ = 0;
struct lean_results_1 _res = {v___x_672_, v_tag_673_};
return _res;
}
}
v___jp_675_:
{
lean_object* v___y_681_; uint8_t v___y_682_; 
lean_inc(v_declName_663_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getMonoDecl_x3f___redArg(v_declName_663_, v___y_680_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
if (v___y_682_ == 0)
{
if (lean_obj_tag(v___y_681_) == 1)
{
lean_object* v_val_683_; lean_object* v_toSignature_684_; lean_object* v_type_685_; lean_object* v___y_686_; uint8_t v___y_687_; 
v_val_683_ = lean_ctor_get(v___y_681_, 0);
lean_inc(v_val_683_);
lean_dec_ref_known(v___y_681_, 1);
v_toSignature_684_ = lean_ctor_get(v_val_683_, 0);
lean_inc_ref(v_toSignature_684_);
lean_dec(v_val_683_);
v_type_685_ = lean_ctor_get(v_toSignature_684_, 2);
lean_inc_ref(v_type_685_);
lean_dec_ref(v_toSignature_684_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_argsToMonoWithFnType(v_args_664_, v_type_685_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
lean_dec_ref(v_args_664_);
if (v___y_687_ == 0)
{
v_args_669_ = v___y_686_;
goto v___jp_668_;
}
else
{
uint8_t v_tag_688_; 
lean_del_object(v___x_666_);
lean_dec(v_declName_663_);
v_tag_688_ = 1;
struct lean_results_1 _res = {v___y_686_, v_tag_688_};
return _res;
}
}
else
{
size_t v_sz_689_; size_t v___x_690_; lean_object* v___y_691_; uint8_t v___y_692_; 
lean_dec(v___y_681_);
v_sz_689_ = lean_array_size(v_args_664_);
v___x_690_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg(v_sz_689_, v___x_690_, v_args_664_, v___y_676_);
v___y_691_ = _res.v0;
v___y_692_ = _res.v1;
}
if (v___y_692_ == 0)
{
v_args_669_ = v___y_691_;
goto v___jp_668_;
}
else
{
uint8_t v_tag_693_; 
lean_del_object(v___x_666_);
lean_dec(v_declName_663_);
v_tag_693_ = 1;
struct lean_results_1 _res = {v___y_691_, v_tag_693_};
return _res;
}
}
}
else
{
uint8_t v_tag_694_; 
lean_del_object(v___x_666_);
lean_dec_ref(v_args_664_);
lean_dec(v_declName_663_);
v_tag_694_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_694_};
return _res;
}
}
}
}
case 4:
{
lean_object* v_fvarId_750_; lean_object* v_args_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_768_; 
v_fvarId_750_ = lean_ctor_get(v_e_637_, 0);
v_args_751_ = lean_ctor_get(v_e_637_, 1);
v_isSharedCheck_768_ = !lean_is_exclusive(v_e_637_);
if (v_isSharedCheck_768_ == 0)
{
v___x_753_ = v_e_637_;
v_isShared_754_ = v_isSharedCheck_768_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_args_751_);
lean_inc(v_fvarId_750_);
lean_dec(v_e_637_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_768_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_755_; uint8_t v___x_756_; 
v___x_755_ = lean_st_ref_get(v_a_638_);
v___x_756_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_argsToMonoWithFnType_spec__0___redArg(v___x_755_, v_fvarId_750_);
lean_dec(v___x_755_);
if (v___x_756_ == 0)
{
size_t v_sz_757_; size_t v___x_758_; lean_object* v___y_759_; uint8_t v___y_760_; 
v_sz_757_ = lean_array_size(v_args_751_);
v___x_758_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg(v_sz_757_, v___x_758_, v_args_751_, v_a_638_);
v___y_759_ = _res.v0;
v___y_760_ = _res.v1;
}
if (v___y_760_ == 0)
{
lean_object* v___x_762_; 
if (v_isShared_754_ == 0)
{
lean_ctor_set(v___x_753_, 1, v___y_759_);
v___x_762_ = v___x_753_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_fvarId_750_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v___y_759_);
v___x_762_ = v_reuseFailAlloc_764_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
uint8_t v_tag_763_; 
v_tag_763_ = 0;
struct lean_results_1 _res = {v___x_762_, v_tag_763_};
return _res;
}
}
else
{
uint8_t v_tag_765_; 
lean_del_object(v___x_753_);
lean_dec(v_fvarId_750_);
v_tag_765_ = 1;
struct lean_results_1 _res = {v___y_759_, v_tag_765_};
return _res;
}
}
else
{
lean_object* v___x_766_; uint8_t v_tag_767_; 
lean_del_object(v___x_753_);
lean_dec_ref(v_args_751_);
lean_dec(v_fvarId_750_);
v___x_766_ = lean_box(1);
v_tag_767_ = 0;
struct lean_results_1 _res = {v___x_766_, v_tag_767_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_769_; 
v_tag_769_ = 0;
struct lean_results_1 _res = {v_e_637_, v_tag_769_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_toMono___boxed(lean_object* v_e_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_res_777_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetValue_toMono(v_e_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_);
v_res_777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_777_, 0, _res.v0);
}
lean_dec(v_a_775_);
lean_dec_ref(v_a_774_);
lean_dec(v_a_773_);
lean_dec_ref(v_a_772_);
lean_dec(v_a_771_);
return v_res_777_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1(lean_object* v_upperBound_778_, lean_object* v_args_779_, lean_object* v_inst_780_, lean_object* v_R_781_, lean_object* v_a_782_, lean_object* v_b_783_, lean_object* v_c_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1___redArg(v_upperBound_778_, v_args_779_, v_a_782_, v_b_783_, v___y_785_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1___boxed(lean_object* v_upperBound_793_, lean_object* v_args_794_, lean_object* v_inst_795_, lean_object* v_R_796_, lean_object* v_a_797_, lean_object* v_b_798_, lean_object* v_c_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
lean_object* v_res_806_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__1(v_upperBound_793_, v_args_794_, v_inst_795_, v_R_796_, v_a_797_, v_b_798_, v_c_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_);
v_res_806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_806_, 0, _res.v0);
}
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
lean_dec(v___y_800_);
lean_dec_ref(v_args_794_);
lean_dec(v_upperBound_793_);
return v_res_806_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_toMono(lean_object* v_decl_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_){
_start:
{
lean_object* v_type_814_; lean_object* v_value_815_; lean_object* v___y_816_; uint8_t v___y_817_; 
v_type_814_ = lean_ctor_get(v_decl_807_, 2);
v_value_815_ = lean_ctor_get(v_decl_807_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_type_814_, v_a_811_, v_a_812_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
if (v___y_817_ == 0)
{
lean_object* v___y_818_; uint8_t v___y_819_; 
lean_inc(v_value_815_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetValue_toMono(v_value_815_, v_a_808_, v_a_809_, v_a_810_, v_a_811_, v_a_812_);
v___y_818_ = _res.v0;
v___y_819_ = _res.v1;
}
if (v___y_819_ == 0)
{
uint8_t v___x_820_; 
v___x_820_ = 0;
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_820_, v_decl_807_, v___y_816_, v___y_818_, v_a_810_);
}
else
{
uint8_t v_tag_823_; 
lean_dec(v___y_816_);
lean_dec_ref(v_decl_807_);
v_tag_823_ = 1;
struct lean_results_1 _res = {v___y_818_, v_tag_823_};
return _res;
}
}
else
{
uint8_t v_tag_824_; 
lean_dec_ref(v_decl_807_);
v_tag_824_ = 1;
struct lean_results_1 _res = {v___y_816_, v_tag_824_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_toMono___boxed(lean_object* v_decl_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_){
_start:
{
lean_object* v_res_832_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_toMono(v_decl_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_);
v_res_832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_832_, 0, _res.v0);
}
lean_dec(v_a_830_);
lean_dec_ref(v_a_829_);
lean_dec(v_a_828_);
lean_dec_ref(v_a_827_);
lean_dec(v_a_826_);
return v_res_832_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__0(lean_object* v_msg_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v_toApplicative_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_904_; 
v___x_840_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0, &l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0);
v___x_841_ = l_StateRefT_x27_instMonad___redArg(v___x_840_);
v_toApplicative_842_ = lean_ctor_get(v___x_841_, 0);
v_isSharedCheck_904_ = !lean_is_exclusive(v___x_841_);
if (v_isSharedCheck_904_ == 0)
{
lean_object* v_unused_905_; 
v_unused_905_ = lean_ctor_get(v___x_841_, 1);
lean_dec(v_unused_905_);
v___x_844_ = v___x_841_;
v_isShared_845_ = v_isSharedCheck_904_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_toApplicative_842_);
lean_dec(v___x_841_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_904_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v_toFunctor_846_; lean_object* v_toSeq_847_; lean_object* v_toSeqLeft_848_; lean_object* v_toSeqRight_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_902_; 
v_toFunctor_846_ = lean_ctor_get(v_toApplicative_842_, 0);
v_toSeq_847_ = lean_ctor_get(v_toApplicative_842_, 2);
v_toSeqLeft_848_ = lean_ctor_get(v_toApplicative_842_, 3);
v_toSeqRight_849_ = lean_ctor_get(v_toApplicative_842_, 4);
v_isSharedCheck_902_ = !lean_is_exclusive(v_toApplicative_842_);
if (v_isSharedCheck_902_ == 0)
{
lean_object* v_unused_903_; 
v_unused_903_ = lean_ctor_get(v_toApplicative_842_, 1);
lean_dec(v_unused_903_);
v___x_851_ = v_toApplicative_842_;
v_isShared_852_ = v_isSharedCheck_902_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_toSeqRight_849_);
lean_inc(v_toSeqLeft_848_);
lean_inc(v_toSeq_847_);
lean_inc(v_toFunctor_846_);
lean_dec(v_toApplicative_842_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_902_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___f_853_; lean_object* v___f_854_; lean_object* v___f_855_; lean_object* v___f_856_; lean_object* v___x_857_; lean_object* v___f_858_; lean_object* v___f_859_; lean_object* v___f_860_; lean_object* v___x_862_; 
v___f_853_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__1));
v___f_854_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__2));
lean_inc_ref(v_toFunctor_846_);
v___f_855_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_855_, 0, v_toFunctor_846_);
v___f_856_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_856_, 0, v_toFunctor_846_);
v___x_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_857_, 0, v___f_855_);
lean_ctor_set(v___x_857_, 1, v___f_856_);
v___f_858_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_858_, 0, v_toSeqRight_849_);
v___f_859_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_859_, 0, v_toSeqLeft_848_);
v___f_860_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_860_, 0, v_toSeq_847_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 4, v___f_858_);
lean_ctor_set(v___x_851_, 3, v___f_859_);
lean_ctor_set(v___x_851_, 2, v___f_860_);
lean_ctor_set(v___x_851_, 1, v___f_853_);
lean_ctor_set(v___x_851_, 0, v___x_857_);
v___x_862_ = v___x_851_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v___x_857_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v___f_853_);
lean_ctor_set(v_reuseFailAlloc_901_, 2, v___f_860_);
lean_ctor_set(v_reuseFailAlloc_901_, 3, v___f_859_);
lean_ctor_set(v_reuseFailAlloc_901_, 4, v___f_858_);
v___x_862_ = v_reuseFailAlloc_901_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
lean_object* v___x_864_; 
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 1, v___f_854_);
lean_ctor_set(v___x_844_, 0, v___x_862_);
v___x_864_ = v___x_844_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v___x_862_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v___f_854_);
v___x_864_ = v_reuseFailAlloc_900_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_865_; lean_object* v_toApplicative_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_898_; 
v___x_865_ = l_StateRefT_x27_instMonad___redArg(v___x_864_);
v_toApplicative_866_ = lean_ctor_get(v___x_865_, 0);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_865_);
if (v_isSharedCheck_898_ == 0)
{
lean_object* v_unused_899_; 
v_unused_899_ = lean_ctor_get(v___x_865_, 1);
lean_dec(v_unused_899_);
v___x_868_ = v___x_865_;
v_isShared_869_ = v_isSharedCheck_898_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_toApplicative_866_);
lean_dec(v___x_865_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_898_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v_toFunctor_870_; lean_object* v_toSeq_871_; lean_object* v_toSeqLeft_872_; lean_object* v_toSeqRight_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_896_; 
v_toFunctor_870_ = lean_ctor_get(v_toApplicative_866_, 0);
v_toSeq_871_ = lean_ctor_get(v_toApplicative_866_, 2);
v_toSeqLeft_872_ = lean_ctor_get(v_toApplicative_866_, 3);
v_toSeqRight_873_ = lean_ctor_get(v_toApplicative_866_, 4);
v_isSharedCheck_896_ = !lean_is_exclusive(v_toApplicative_866_);
if (v_isSharedCheck_896_ == 0)
{
lean_object* v_unused_897_; 
v_unused_897_ = lean_ctor_get(v_toApplicative_866_, 1);
lean_dec(v_unused_897_);
v___x_875_ = v_toApplicative_866_;
v_isShared_876_ = v_isSharedCheck_896_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_toSeqRight_873_);
lean_inc(v_toSeqLeft_872_);
lean_inc(v_toSeq_871_);
lean_inc(v_toFunctor_870_);
lean_dec(v_toApplicative_866_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_896_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v___f_877_; lean_object* v___f_878_; lean_object* v___f_879_; lean_object* v___f_880_; lean_object* v___x_881_; lean_object* v___f_882_; lean_object* v___f_883_; lean_object* v___f_884_; lean_object* v___x_886_; 
v___f_877_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__3));
v___f_878_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__4));
lean_inc_ref(v_toFunctor_870_);
v___f_879_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_879_, 0, v_toFunctor_870_);
v___f_880_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_880_, 0, v_toFunctor_870_);
v___x_881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_881_, 0, v___f_879_);
lean_ctor_set(v___x_881_, 1, v___f_880_);
v___f_882_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_882_, 0, v_toSeqRight_873_);
v___f_883_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_883_, 0, v_toSeqLeft_872_);
v___f_884_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_884_, 0, v_toSeq_871_);
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 4, v___f_882_);
lean_ctor_set(v___x_875_, 3, v___f_883_);
lean_ctor_set(v___x_875_, 2, v___f_884_);
lean_ctor_set(v___x_875_, 1, v___f_877_);
lean_ctor_set(v___x_875_, 0, v___x_881_);
v___x_886_ = v___x_875_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v___x_881_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v___f_877_);
lean_ctor_set(v_reuseFailAlloc_895_, 2, v___f_884_);
lean_ctor_set(v_reuseFailAlloc_895_, 3, v___f_883_);
lean_ctor_set(v_reuseFailAlloc_895_, 4, v___f_882_);
v___x_886_ = v_reuseFailAlloc_895_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
lean_object* v___x_888_; 
if (v_isShared_869_ == 0)
{
lean_ctor_set(v___x_868_, 1, v___f_878_);
lean_ctor_set(v___x_868_, 0, v___x_886_);
v___x_888_ = v___x_868_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v___x_886_);
lean_ctor_set(v_reuseFailAlloc_894_, 1, v___f_878_);
v___x_888_ = v_reuseFailAlloc_894_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_3833__overap_892_; lean_object* v___x_893_; 
v___x_889_ = l_StateRefT_x27_instMonad___redArg(v___x_888_);
v___x_890_ = lean_box(0);
v___x_891_ = l_instInhabitedOfMonad___redArg(v___x_889_, v___x_890_);
v___x_3833__overap_892_ = lean_panic_fn_borrowed(v___x_891_, v_msg_833_);
lean_dec(v___x_891_);
lean_inc(v___y_838_);
lean_inc_ref(v___y_837_);
lean_inc(v___y_836_);
lean_inc_ref(v___y_835_);
lean_inc(v___y_834_);
v___x_893_ = lean_apply_6(v___x_3833__overap_892_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_893_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_893_);
lean_dec_ref(v___x_893_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__0___boxed(lean_object* v_msg_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
lean_object* v_res_913_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__0(v_msg_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
v_res_913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_913_, 0, _res.v0);
}
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec(v___y_907_);
return v_res_913_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
v___x_915_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_916_ = lean_unsigned_to_nat(11u);
v___x_917_ = lean_unsigned_to_nat(124u);
v___x_918_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__0));
v___x_919_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_920_ = l_mkPanicMessageWithDecl(v___x_919_, v___x_918_, v___x_917_, v___x_916_, v___x_915_);
return v___x_920_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg(lean_object* v_upperBound_921_, lean_object* v_a_922_, lean_object* v_b_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
lean_object* v_a_931_; uint8_t v___x_936_; 
v___x_936_ = lean_nat_dec_lt(v_a_922_, v_upperBound_921_);
if (v___x_936_ == 0)
{
uint8_t v_tag_937_; 
lean_dec(v_a_922_);
v_tag_937_ = 0;
struct lean_results_1 _res = {v_b_923_, v_tag_937_};
return _res;
}
else
{
if (lean_ptr_tag(v_b_923_) == 7)
{
lean_object* v_body_938_; 
v_body_938_ = lean_ctor_get(v_b_923_, 2);
lean_inc_ref(v_body_938_);
lean_dec_ref_known(v_b_923_, 3);
v_a_931_ = v_body_938_;
goto v___jp_930_;
}
else
{
lean_object* v___x_939_; lean_object* v___y_940_; uint8_t v___y_941_; 
v___x_939_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__1);
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__0(v___x_939_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v___y_940_ = _res.v0;
v___y_941_ = _res.v1;
}
if (v___y_941_ == 0)
{
lean_dec(v___y_940_);
v_a_931_ = v_b_923_;
goto v___jp_930_;
}
else
{
uint8_t v_tag_942_; 
lean_dec_ref(v_b_923_);
lean_dec(v_a_922_);
v_tag_942_ = 1;
struct lean_results_1 _res = {v___y_940_, v_tag_942_};
return _res;
}
}
}
v___jp_930_:
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = lean_unsigned_to_nat(1u);
v___x_933_ = lean_nat_add(v_a_922_, v___x_932_);
lean_dec(v_a_922_);
v_a_922_ = v___x_933_;
v_b_923_ = v_a_931_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___boxed(lean_object* v_upperBound_943_, lean_object* v_a_944_, lean_object* v_b_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_){
_start:
{
lean_object* v_res_952_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg(v_upperBound_943_, v_a_944_, v_b_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_);
v_res_952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_952_, 0, _res.v0);
}
lean_dec(v___y_950_);
lean_dec_ref(v___y_949_);
lean_dec(v___y_948_);
lean_dec_ref(v___y_947_);
lean_dec(v___y_946_);
lean_dec(v_upperBound_943_);
return v_res_952_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_953_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_954_ = lean_unsigned_to_nat(11u);
v___x_955_ = lean_unsigned_to_nat(132u);
v___x_956_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg___closed__0));
v___x_957_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_958_ = l_mkPanicMessageWithDecl(v___x_957_, v___x_956_, v___x_955_, v___x_954_, v___x_953_);
return v___x_958_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg(lean_object* v_upperBound_959_, lean_object* v_a_960_, lean_object* v_b_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_){
_start:
{
lean_object* v_a_969_; uint8_t v___x_974_; 
v___x_974_ = lean_nat_dec_lt(v_a_960_, v_upperBound_959_);
if (v___x_974_ == 0)
{
uint8_t v_tag_975_; 
lean_dec(v_a_960_);
v_tag_975_ = 0;
struct lean_results_1 _res = {v_b_961_, v_tag_975_};
return _res;
}
else
{
lean_object* v_fst_976_; 
v_fst_976_ = lean_ctor_get(v_b_961_, 0);
lean_inc(v_fst_976_);
if (lean_obj_tag(v_fst_976_) == 7)
{
lean_object* v_snd_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_996_; 
v_snd_977_ = lean_ctor_get(v_b_961_, 1);
v_isSharedCheck_996_ = !lean_is_exclusive(v_b_961_);
if (v_isSharedCheck_996_ == 0)
{
lean_object* v_unused_997_; 
v_unused_997_ = lean_ctor_get(v_b_961_, 0);
lean_dec(v_unused_997_);
v___x_979_ = v_b_961_;
v_isShared_980_ = v_isSharedCheck_996_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_snd_977_);
lean_dec(v_b_961_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_996_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v_binderName_981_; lean_object* v_binderType_982_; lean_object* v_body_983_; lean_object* v___y_984_; uint8_t v___y_985_; 
v_binderName_981_ = lean_ctor_get(v_fst_976_, 0);
lean_inc(v_binderName_981_);
v_binderType_982_ = lean_ctor_get(v_fst_976_, 1);
lean_inc_ref(v_binderType_982_);
v_body_983_ = lean_ctor_get(v_fst_976_, 2);
lean_inc_ref(v_body_983_);
lean_dec_ref_known(v_fst_976_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_binderType_982_, v___y_965_, v___y_966_);
v___y_984_ = _res.v0;
v___y_985_ = _res.v1;
}
lean_dec_ref(v_binderType_982_);
if (v___y_985_ == 0)
{
uint8_t v___x_986_; uint8_t v___x_987_; lean_object* v___y_988_; uint8_t v___y_989_; 
v___x_986_ = 0;
v___x_987_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkParam(v___x_986_, v_binderName_981_, v___y_984_, v___x_987_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
v___y_988_ = _res.v0;
v___y_989_ = _res.v1;
}
if (v___y_989_ == 0)
{
lean_object* v___x_990_; lean_object* v___x_992_; 
v___x_990_ = lean_array_push(v_snd_977_, v___y_988_);
if (v_isShared_980_ == 0)
{
lean_ctor_set(v___x_979_, 1, v___x_990_);
lean_ctor_set(v___x_979_, 0, v_body_983_);
v___x_992_ = v___x_979_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_body_983_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v___x_990_);
v___x_992_ = v_reuseFailAlloc_993_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
v_a_969_ = v___x_992_;
goto v___jp_968_;
}
}
else
{
uint8_t v_tag_994_; 
lean_dec_ref(v_body_983_);
lean_del_object(v___x_979_);
lean_dec(v_snd_977_);
lean_dec(v_a_960_);
v_tag_994_ = 1;
struct lean_results_1 _res = {v___y_988_, v_tag_994_};
return _res;
}
}
else
{
uint8_t v_tag_995_; 
lean_dec_ref(v_body_983_);
lean_dec(v_binderName_981_);
lean_del_object(v___x_979_);
lean_dec(v_snd_977_);
lean_dec(v_a_960_);
v_tag_995_ = 1;
struct lean_results_1 _res = {v___y_984_, v_tag_995_};
return _res;
}
}
}
else
{
lean_object* v_snd_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1009_; 
v_snd_998_ = lean_ctor_get(v_b_961_, 1);
v_isSharedCheck_1009_ = !lean_is_exclusive(v_b_961_);
if (v_isSharedCheck_1009_ == 0)
{
lean_object* v_unused_1010_; 
v_unused_1010_ = lean_ctor_get(v_b_961_, 0);
lean_dec(v_unused_1010_);
v___x_1000_ = v_b_961_;
v_isShared_1001_ = v_isSharedCheck_1009_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_snd_998_);
lean_dec(v_b_961_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1009_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1002_; lean_object* v___y_1003_; uint8_t v___y_1004_; 
v___x_1002_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg___closed__0);
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__0(v___x_1002_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
v___y_1003_ = _res.v0;
v___y_1004_ = _res.v1;
}
if (v___y_1004_ == 0)
{
lean_object* v___x_1006_; 
lean_dec(v___y_1003_);
if (v_isShared_1001_ == 0)
{
v___x_1006_ = v___x_1000_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v_fst_976_);
lean_ctor_set(v_reuseFailAlloc_1007_, 1, v_snd_998_);
v___x_1006_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
v_a_969_ = v___x_1006_;
goto v___jp_968_;
}
}
else
{
uint8_t v_tag_1008_; 
lean_del_object(v___x_1000_);
lean_dec(v_snd_998_);
lean_dec(v_fst_976_);
lean_dec(v_a_960_);
v_tag_1008_ = 1;
struct lean_results_1 _res = {v___y_1003_, v_tag_1008_};
return _res;
}
}
}
}
v___jp_968_:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = lean_unsigned_to_nat(1u);
v___x_971_ = lean_nat_add(v_a_960_, v___x_970_);
lean_dec(v_a_960_);
v_a_960_ = v___x_971_;
v_b_961_ = v_a_969_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg___boxed(lean_object* v_upperBound_1011_, lean_object* v_a_1012_, lean_object* v_b_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v_res_1020_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg(v_upperBound_1011_, v_a_1012_, v_b_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v_res_1020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1020_, 0, _res.v0);
}
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
lean_dec(v___y_1014_);
lean_dec(v_upperBound_1011_);
return v_res_1020_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkFieldParamsForComputedFields(lean_object* v_ctorType_1021_, lean_object* v_numParams_1022_, lean_object* v_numNewFields_1023_, lean_object* v_oldFields_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_){
_start:
{
lean_object* v___x_1031_; lean_object* v___y_1032_; uint8_t v___y_1033_; 
v___x_1031_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg(v_numParams_1022_, v___x_1031_, v_ctorType_1021_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
v___y_1032_ = _res.v0;
v___y_1033_ = _res.v1;
}
if (v___y_1033_ == 0)
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
v___x_1034_ = lean_array_get_size(v_oldFields_1024_);
v___x_1035_ = lean_nat_add(v___x_1034_, v_numNewFields_1023_);
v___x_1036_ = lean_mk_empty_array_with_capacity(v___x_1035_);
lean_dec(v___x_1035_);
v___x_1037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___y_1032_);
lean_ctor_set(v___x_1037_, 1, v___x_1036_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg(v_numNewFields_1023_, v___x_1031_, v___x_1037_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
lean_object* v_snd_1040_; lean_object* v___x_1041_; uint8_t v_tag_1042_; 
v_snd_1040_ = lean_ctor_get(v___y_1038_, 1);
lean_inc(v_snd_1040_);
lean_dec(v___y_1038_);
v___x_1041_ = l_Array_append___redArg(v_snd_1040_, v_oldFields_1024_);
v_tag_1042_ = 0;
struct lean_results_1 _res = {v___x_1041_, v_tag_1042_};
return _res;
}
else
{
uint8_t v_tag_1043_; 
v_tag_1043_ = 1;
struct lean_results_1 _res = {v___y_1038_, v_tag_1043_};
return _res;
}
}
else
{
uint8_t v_tag_1044_; 
v_tag_1044_ = 1;
struct lean_results_1 _res = {v___y_1032_, v_tag_1044_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkFieldParamsForComputedFields___boxed(lean_object* v_ctorType_1045_, lean_object* v_numParams_1046_, lean_object* v_numNewFields_1047_, lean_object* v_oldFields_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_){
_start:
{
lean_object* v_res_1055_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFieldParamsForComputedFields(v_ctorType_1045_, v_numParams_1046_, v_numNewFields_1047_, v_oldFields_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_);
v_res_1055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1055_, 0, _res.v0);
}
lean_dec(v_a_1053_);
lean_dec_ref(v_a_1052_);
lean_dec(v_a_1051_);
lean_dec_ref(v_a_1050_);
lean_dec(v_a_1049_);
lean_dec_ref(v_oldFields_1048_);
lean_dec(v_numNewFields_1047_);
lean_dec(v_numParams_1046_);
return v_res_1055_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1(lean_object* v_upperBound_1056_, lean_object* v_inst_1057_, lean_object* v_R_1058_, lean_object* v_a_1059_, lean_object* v_b_1060_, lean_object* v_c_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___redArg(v_upperBound_1056_, v_a_1059_, v_b_1060_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1___boxed(lean_object* v_upperBound_1070_, lean_object* v_inst_1071_, lean_object* v_R_1072_, lean_object* v_a_1073_, lean_object* v_b_1074_, lean_object* v_c_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v_res_1082_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__1(v_upperBound_1070_, v_inst_1071_, v_R_1072_, v_a_1073_, v_b_1074_, v_c_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_);
v_res_1082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1082_, 0, _res.v0);
}
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
lean_dec(v___y_1076_);
lean_dec(v_upperBound_1070_);
return v_res_1082_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2(lean_object* v_upperBound_1083_, lean_object* v_inst_1084_, lean_object* v_R_1085_, lean_object* v_a_1086_, lean_object* v_b_1087_, lean_object* v_c_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___redArg(v_upperBound_1083_, v_a_1086_, v_b_1087_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2___boxed(lean_object* v_upperBound_1097_, lean_object* v_inst_1098_, lean_object* v_R_1099_, lean_object* v_a_1100_, lean_object* v_b_1101_, lean_object* v_c_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v_res_1109_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkFieldParamsForComputedFields_spec__2(v_upperBound_1097_, v_inst_1098_, v_R_1099_, v_a_1100_, v_b_1101_, v_c_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
v_res_1109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1109_, 0, _res.v0);
}
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1103_);
lean_dec(v_upperBound_1097_);
return v_res_1109_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1110_; 
v___x_1110_ = l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
return v___x_1110_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5(lean_object* v_msg_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v_toApplicative_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1182_; 
v___x_1118_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0, &l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0);
v___x_1119_ = l_StateRefT_x27_instMonad___redArg(v___x_1118_);
v_toApplicative_1120_ = lean_ctor_get(v___x_1119_, 0);
v_isSharedCheck_1182_ = !lean_is_exclusive(v___x_1119_);
if (v_isSharedCheck_1182_ == 0)
{
lean_object* v_unused_1183_; 
v_unused_1183_ = lean_ctor_get(v___x_1119_, 1);
lean_dec(v_unused_1183_);
v___x_1122_ = v___x_1119_;
v_isShared_1123_ = v_isSharedCheck_1182_;
goto v_resetjp_1121_;
}
else
{
lean_inc(v_toApplicative_1120_);
lean_dec(v___x_1119_);
v___x_1122_ = lean_box(0);
v_isShared_1123_ = v_isSharedCheck_1182_;
goto v_resetjp_1121_;
}
v_resetjp_1121_:
{
lean_object* v_toFunctor_1124_; lean_object* v_toSeq_1125_; lean_object* v_toSeqLeft_1126_; lean_object* v_toSeqRight_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1180_; 
v_toFunctor_1124_ = lean_ctor_get(v_toApplicative_1120_, 0);
v_toSeq_1125_ = lean_ctor_get(v_toApplicative_1120_, 2);
v_toSeqLeft_1126_ = lean_ctor_get(v_toApplicative_1120_, 3);
v_toSeqRight_1127_ = lean_ctor_get(v_toApplicative_1120_, 4);
v_isSharedCheck_1180_ = !lean_is_exclusive(v_toApplicative_1120_);
if (v_isSharedCheck_1180_ == 0)
{
lean_object* v_unused_1181_; 
v_unused_1181_ = lean_ctor_get(v_toApplicative_1120_, 1);
lean_dec(v_unused_1181_);
v___x_1129_ = v_toApplicative_1120_;
v_isShared_1130_ = v_isSharedCheck_1180_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_toSeqRight_1127_);
lean_inc(v_toSeqLeft_1126_);
lean_inc(v_toSeq_1125_);
lean_inc(v_toFunctor_1124_);
lean_dec(v_toApplicative_1120_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1180_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___f_1131_; lean_object* v___f_1132_; lean_object* v___f_1133_; lean_object* v___f_1134_; lean_object* v___x_1135_; lean_object* v___f_1136_; lean_object* v___f_1137_; lean_object* v___f_1138_; lean_object* v___x_1140_; 
v___f_1131_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__1));
v___f_1132_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1124_);
v___f_1133_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1133_, 0, v_toFunctor_1124_);
v___f_1134_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1134_, 0, v_toFunctor_1124_);
v___x_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1135_, 0, v___f_1133_);
lean_ctor_set(v___x_1135_, 1, v___f_1134_);
v___f_1136_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1136_, 0, v_toSeqRight_1127_);
v___f_1137_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1137_, 0, v_toSeqLeft_1126_);
v___f_1138_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1138_, 0, v_toSeq_1125_);
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 4, v___f_1136_);
lean_ctor_set(v___x_1129_, 3, v___f_1137_);
lean_ctor_set(v___x_1129_, 2, v___f_1138_);
lean_ctor_set(v___x_1129_, 1, v___f_1131_);
lean_ctor_set(v___x_1129_, 0, v___x_1135_);
v___x_1140_ = v___x_1129_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1135_);
lean_ctor_set(v_reuseFailAlloc_1179_, 1, v___f_1131_);
lean_ctor_set(v_reuseFailAlloc_1179_, 2, v___f_1138_);
lean_ctor_set(v_reuseFailAlloc_1179_, 3, v___f_1137_);
lean_ctor_set(v_reuseFailAlloc_1179_, 4, v___f_1136_);
v___x_1140_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
lean_object* v___x_1142_; 
if (v_isShared_1123_ == 0)
{
lean_ctor_set(v___x_1122_, 1, v___f_1132_);
lean_ctor_set(v___x_1122_, 0, v___x_1140_);
v___x_1142_ = v___x_1122_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v___x_1140_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v___f_1132_);
v___x_1142_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
lean_object* v___x_1143_; lean_object* v_toApplicative_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1176_; 
v___x_1143_ = l_StateRefT_x27_instMonad___redArg(v___x_1142_);
v_toApplicative_1144_ = lean_ctor_get(v___x_1143_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1176_ == 0)
{
lean_object* v_unused_1177_; 
v_unused_1177_ = lean_ctor_get(v___x_1143_, 1);
lean_dec(v_unused_1177_);
v___x_1146_ = v___x_1143_;
v_isShared_1147_ = v_isSharedCheck_1176_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_toApplicative_1144_);
lean_dec(v___x_1143_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1176_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v_toFunctor_1148_; lean_object* v_toSeq_1149_; lean_object* v_toSeqLeft_1150_; lean_object* v_toSeqRight_1151_; lean_object* v___x_1153_; uint8_t v_isShared_1154_; uint8_t v_isSharedCheck_1174_; 
v_toFunctor_1148_ = lean_ctor_get(v_toApplicative_1144_, 0);
v_toSeq_1149_ = lean_ctor_get(v_toApplicative_1144_, 2);
v_toSeqLeft_1150_ = lean_ctor_get(v_toApplicative_1144_, 3);
v_toSeqRight_1151_ = lean_ctor_get(v_toApplicative_1144_, 4);
v_isSharedCheck_1174_ = !lean_is_exclusive(v_toApplicative_1144_);
if (v_isSharedCheck_1174_ == 0)
{
lean_object* v_unused_1175_; 
v_unused_1175_ = lean_ctor_get(v_toApplicative_1144_, 1);
lean_dec(v_unused_1175_);
v___x_1153_ = v_toApplicative_1144_;
v_isShared_1154_ = v_isSharedCheck_1174_;
goto v_resetjp_1152_;
}
else
{
lean_inc(v_toSeqRight_1151_);
lean_inc(v_toSeqLeft_1150_);
lean_inc(v_toSeq_1149_);
lean_inc(v_toFunctor_1148_);
lean_dec(v_toApplicative_1144_);
v___x_1153_ = lean_box(0);
v_isShared_1154_ = v_isSharedCheck_1174_;
goto v_resetjp_1152_;
}
v_resetjp_1152_:
{
lean_object* v___f_1155_; lean_object* v___f_1156_; lean_object* v___f_1157_; lean_object* v___f_1158_; lean_object* v___x_1159_; lean_object* v___f_1160_; lean_object* v___f_1161_; lean_object* v___f_1162_; lean_object* v___x_1164_; 
v___f_1155_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__3));
v___f_1156_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__4));
lean_inc_ref(v_toFunctor_1148_);
v___f_1157_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1157_, 0, v_toFunctor_1148_);
v___f_1158_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1158_, 0, v_toFunctor_1148_);
v___x_1159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___f_1157_);
lean_ctor_set(v___x_1159_, 1, v___f_1158_);
v___f_1160_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1160_, 0, v_toSeqRight_1151_);
v___f_1161_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1161_, 0, v_toSeqLeft_1150_);
v___f_1162_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1162_, 0, v_toSeq_1149_);
if (v_isShared_1154_ == 0)
{
lean_ctor_set(v___x_1153_, 4, v___f_1160_);
lean_ctor_set(v___x_1153_, 3, v___f_1161_);
lean_ctor_set(v___x_1153_, 2, v___f_1162_);
lean_ctor_set(v___x_1153_, 1, v___f_1155_);
lean_ctor_set(v___x_1153_, 0, v___x_1159_);
v___x_1164_ = v___x_1153_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v___x_1159_);
lean_ctor_set(v_reuseFailAlloc_1173_, 1, v___f_1155_);
lean_ctor_set(v_reuseFailAlloc_1173_, 2, v___f_1162_);
lean_ctor_set(v_reuseFailAlloc_1173_, 3, v___f_1161_);
lean_ctor_set(v_reuseFailAlloc_1173_, 4, v___f_1160_);
v___x_1164_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1166_; 
if (v_isShared_1147_ == 0)
{
lean_ctor_set(v___x_1146_, 1, v___f_1156_);
lean_ctor_set(v___x_1146_, 0, v___x_1164_);
v___x_1166_ = v___x_1146_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1164_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v___f_1156_);
v___x_1166_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_27812__overap_1170_; lean_object* v___x_1171_; 
v___x_1167_ = l_StateRefT_x27_instMonad___redArg(v___x_1166_);
v___x_1168_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_1169_ = l_instInhabitedOfMonad___redArg(v___x_1167_, v___x_1168_);
v___x_27812__overap_1170_ = lean_panic_fn_borrowed(v___x_1169_, v_msg_1111_);
lean_dec(v___x_1169_);
lean_inc(v___y_1116_);
lean_inc_ref(v___y_1115_);
lean_inc(v___y_1114_);
lean_inc_ref(v___y_1113_);
lean_inc(v___y_1112_);
v___x_1171_ = lean_apply_6(v___x_27812__overap_1170_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1171_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1171_);
lean_dec_ref(v___x_1171_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___boxed(lean_object* v_msg_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_){
_start:
{
lean_object* v_res_1191_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5(v_msg_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v_res_1191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1191_, 0, _res.v0);
}
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
return v_res_1191_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(lean_object* v_msg_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_){
_start:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v_toApplicative_1202_; lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1264_; 
v___x_1200_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0, &l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__0);
v___x_1201_ = l_StateRefT_x27_instMonad___redArg(v___x_1200_);
v_toApplicative_1202_ = lean_ctor_get(v___x_1201_, 0);
v_isSharedCheck_1264_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1264_ == 0)
{
lean_object* v_unused_1265_; 
v_unused_1265_ = lean_ctor_get(v___x_1201_, 1);
lean_dec(v_unused_1265_);
v___x_1204_ = v___x_1201_;
v_isShared_1205_ = v_isSharedCheck_1264_;
goto v_resetjp_1203_;
}
else
{
lean_inc(v_toApplicative_1202_);
lean_dec(v___x_1201_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1264_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v_toFunctor_1206_; lean_object* v_toSeq_1207_; lean_object* v_toSeqLeft_1208_; lean_object* v_toSeqRight_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1262_; 
v_toFunctor_1206_ = lean_ctor_get(v_toApplicative_1202_, 0);
v_toSeq_1207_ = lean_ctor_get(v_toApplicative_1202_, 2);
v_toSeqLeft_1208_ = lean_ctor_get(v_toApplicative_1202_, 3);
v_toSeqRight_1209_ = lean_ctor_get(v_toApplicative_1202_, 4);
v_isSharedCheck_1262_ = !lean_is_exclusive(v_toApplicative_1202_);
if (v_isSharedCheck_1262_ == 0)
{
lean_object* v_unused_1263_; 
v_unused_1263_ = lean_ctor_get(v_toApplicative_1202_, 1);
lean_dec(v_unused_1263_);
v___x_1211_ = v_toApplicative_1202_;
v_isShared_1212_ = v_isSharedCheck_1262_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_toSeqRight_1209_);
lean_inc(v_toSeqLeft_1208_);
lean_inc(v_toSeq_1207_);
lean_inc(v_toFunctor_1206_);
lean_dec(v_toApplicative_1202_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1262_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___f_1213_; lean_object* v___f_1214_; lean_object* v___f_1215_; lean_object* v___f_1216_; lean_object* v___x_1217_; lean_object* v___f_1218_; lean_object* v___f_1219_; lean_object* v___f_1220_; lean_object* v___x_1222_; 
v___f_1213_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__1));
v___f_1214_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1206_);
v___f_1215_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1215_, 0, v_toFunctor_1206_);
v___f_1216_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1216_, 0, v_toFunctor_1206_);
v___x_1217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1217_, 0, v___f_1215_);
lean_ctor_set(v___x_1217_, 1, v___f_1216_);
v___f_1218_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1218_, 0, v_toSeqRight_1209_);
v___f_1219_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1219_, 0, v_toSeqLeft_1208_);
v___f_1220_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1220_, 0, v_toSeq_1207_);
if (v_isShared_1212_ == 0)
{
lean_ctor_set(v___x_1211_, 4, v___f_1218_);
lean_ctor_set(v___x_1211_, 3, v___f_1219_);
lean_ctor_set(v___x_1211_, 2, v___f_1220_);
lean_ctor_set(v___x_1211_, 1, v___f_1213_);
lean_ctor_set(v___x_1211_, 0, v___x_1217_);
v___x_1222_ = v___x_1211_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v___x_1217_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v___f_1213_);
lean_ctor_set(v_reuseFailAlloc_1261_, 2, v___f_1220_);
lean_ctor_set(v_reuseFailAlloc_1261_, 3, v___f_1219_);
lean_ctor_set(v_reuseFailAlloc_1261_, 4, v___f_1218_);
v___x_1222_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
lean_object* v___x_1224_; 
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 1, v___f_1214_);
lean_ctor_set(v___x_1204_, 0, v___x_1222_);
v___x_1224_ = v___x_1204_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v___x_1222_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v___f_1214_);
v___x_1224_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
lean_object* v___x_1225_; lean_object* v_toApplicative_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1258_; 
v___x_1225_ = l_StateRefT_x27_instMonad___redArg(v___x_1224_);
v_toApplicative_1226_ = lean_ctor_get(v___x_1225_, 0);
v_isSharedCheck_1258_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1258_ == 0)
{
lean_object* v_unused_1259_; 
v_unused_1259_ = lean_ctor_get(v___x_1225_, 1);
lean_dec(v_unused_1259_);
v___x_1228_ = v___x_1225_;
v_isShared_1229_ = v_isSharedCheck_1258_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_toApplicative_1226_);
lean_dec(v___x_1225_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1258_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v_toFunctor_1230_; lean_object* v_toSeq_1231_; lean_object* v_toSeqLeft_1232_; lean_object* v_toSeqRight_1233_; lean_object* v___x_1235_; uint8_t v_isShared_1236_; uint8_t v_isSharedCheck_1256_; 
v_toFunctor_1230_ = lean_ctor_get(v_toApplicative_1226_, 0);
v_toSeq_1231_ = lean_ctor_get(v_toApplicative_1226_, 2);
v_toSeqLeft_1232_ = lean_ctor_get(v_toApplicative_1226_, 3);
v_toSeqRight_1233_ = lean_ctor_get(v_toApplicative_1226_, 4);
v_isSharedCheck_1256_ = !lean_is_exclusive(v_toApplicative_1226_);
if (v_isSharedCheck_1256_ == 0)
{
lean_object* v_unused_1257_; 
v_unused_1257_ = lean_ctor_get(v_toApplicative_1226_, 1);
lean_dec(v_unused_1257_);
v___x_1235_ = v_toApplicative_1226_;
v_isShared_1236_ = v_isSharedCheck_1256_;
goto v_resetjp_1234_;
}
else
{
lean_inc(v_toSeqRight_1233_);
lean_inc(v_toSeqLeft_1232_);
lean_inc(v_toSeq_1231_);
lean_inc(v_toFunctor_1230_);
lean_dec(v_toApplicative_1226_);
v___x_1235_ = lean_box(0);
v_isShared_1236_ = v_isSharedCheck_1256_;
goto v_resetjp_1234_;
}
v_resetjp_1234_:
{
lean_object* v___f_1237_; lean_object* v___f_1238_; lean_object* v___f_1239_; lean_object* v___f_1240_; lean_object* v___x_1241_; lean_object* v___f_1242_; lean_object* v___f_1243_; lean_object* v___f_1244_; lean_object* v___x_1246_; 
v___f_1237_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__3));
v___f_1238_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_LetValue_toMono_spec__0___closed__4));
lean_inc_ref(v_toFunctor_1230_);
v___f_1239_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1239_, 0, v_toFunctor_1230_);
v___f_1240_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1240_, 0, v_toFunctor_1230_);
v___x_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1241_, 0, v___f_1239_);
lean_ctor_set(v___x_1241_, 1, v___f_1240_);
v___f_1242_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1242_, 0, v_toSeqRight_1233_);
v___f_1243_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1243_, 0, v_toSeqLeft_1232_);
v___f_1244_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1244_, 0, v_toSeq_1231_);
if (v_isShared_1236_ == 0)
{
lean_ctor_set(v___x_1235_, 4, v___f_1242_);
lean_ctor_set(v___x_1235_, 3, v___f_1243_);
lean_ctor_set(v___x_1235_, 2, v___f_1244_);
lean_ctor_set(v___x_1235_, 1, v___f_1237_);
lean_ctor_set(v___x_1235_, 0, v___x_1241_);
v___x_1246_ = v___x_1235_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v___x_1241_);
lean_ctor_set(v_reuseFailAlloc_1255_, 1, v___f_1237_);
lean_ctor_set(v_reuseFailAlloc_1255_, 2, v___f_1244_);
lean_ctor_set(v_reuseFailAlloc_1255_, 3, v___f_1243_);
lean_ctor_set(v_reuseFailAlloc_1255_, 4, v___f_1242_);
v___x_1246_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
lean_object* v___x_1248_; 
if (v_isShared_1229_ == 0)
{
lean_ctor_set(v___x_1228_, 1, v___f_1238_);
lean_ctor_set(v___x_1228_, 0, v___x_1246_);
v___x_1248_ = v___x_1228_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1254_; 
v_reuseFailAlloc_1254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1254_, 0, v___x_1246_);
lean_ctor_set(v_reuseFailAlloc_1254_, 1, v___f_1238_);
v___x_1248_ = v_reuseFailAlloc_1254_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_27596__overap_1252_; lean_object* v___x_1253_; 
v___x_1249_ = l_StateRefT_x27_instMonad___redArg(v___x_1248_);
v___x_1250_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___closed__0);
v___x_1251_ = l_instInhabitedOfMonad___redArg(v___x_1249_, v___x_1250_);
v___x_27596__overap_1252_ = lean_panic_fn_borrowed(v___x_1251_, v_msg_1193_);
lean_dec(v___x_1251_);
lean_inc(v___y_1198_);
lean_inc_ref(v___y_1197_);
lean_inc(v___y_1196_);
lean_inc_ref(v___y_1195_);
lean_inc(v___y_1194_);
v___x_1253_ = lean_apply_6(v___x_27596__overap_1252_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1253_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1253_);
lean_dec_ref(v___x_1253_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___boxed(lean_object* v_msg_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_){
_start:
{
lean_object* v_res_1273_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v_msg_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_);
v_res_1273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1273_, 0, _res.v0);
}
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
lean_dec(v___y_1267_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__2(lean_object* v_msg_1274_){
_start:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; 
v___x_1275_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3___closed__0);
v___x_1276_ = lean_panic_fn_borrowed(v___x_1275_, v_msg_1274_);
return v___x_1276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___redArg(size_t v_sz_1277_, size_t v_i_1278_, lean_object* v_bs_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
uint8_t v___x_1285_; 
v___x_1285_ = lean_usize_dec_lt(v_i_1278_, v_sz_1277_);
if (v___x_1285_ == 0)
{
uint8_t v_tag_1286_; 
v_tag_1286_ = 0;
struct lean_results_1 _res = {v_bs_1279_, v_tag_1286_};
return _res;
}
else
{
lean_object* v_v_1287_; lean_object* v___x_1288_; lean_object* v_bs_x27_1289_; lean_object* v___y_1290_; uint8_t v___y_1291_; 
v_v_1287_ = lean_array_uget(v_bs_1279_, v_i_1278_);
v___x_1288_ = lean_unsigned_to_nat(0u);
v_bs_x27_1289_ = lean_array_uset(v_bs_1279_, v_i_1278_, v___x_1288_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_toMono___redArg(v_v_1287_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_);
v___y_1290_ = _res.v0;
v___y_1291_ = _res.v1;
}
if (v___y_1291_ == 0)
{
size_t v___x_1292_; size_t v___x_1293_; lean_object* v___x_1294_; 
v___x_1292_ = ((size_t)1ULL);
v___x_1293_ = lean_usize_add(v_i_1278_, v___x_1292_);
v___x_1294_ = lean_array_uset(v_bs_x27_1289_, v_i_1278_, v___y_1290_);
v_i_1278_ = v___x_1293_;
v_bs_1279_ = v___x_1294_;
goto _start;
}
else
{
uint8_t v_tag_1297_; 
lean_dec_ref(v_bs_x27_1289_);
v_tag_1297_ = 1;
struct lean_results_1 _res = {v___y_1290_, v_tag_1297_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___redArg___boxed(lean_object* v_sz_1298_, lean_object* v_i_1299_, lean_object* v_bs_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
size_t v_sz_boxed_1306_; size_t v_i_boxed_1307_; lean_object* v_res_1308_; 
v_sz_boxed_1306_ = lean_unbox_usize(v_sz_1298_);
lean_dec(v_sz_1298_);
v_i_boxed_1307_ = lean_unbox_usize(v_i_1299_);
lean_dec(v_i_1299_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___redArg(v_sz_boxed_1306_, v_i_boxed_1307_, v_bs_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_);
v_res_1308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1308_, 0, _res.v0);
}
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec(v___y_1301_);
return v_res_1308_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Code_toMono___closed__1(void){
_start:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1311_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__0));
v___x_1312_ = lean_unsigned_to_nat(66u);
v___x_1313_ = lean_unsigned_to_nat(365u);
v___x_1314_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__0));
v___x_1315_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1316_ = l_mkPanicMessageWithDecl(v___x_1315_, v___x_1314_, v___x_1313_, v___x_1312_, v___x_1311_);
return v___x_1316_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Code_toMono___closed__4(void){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1319_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_1320_ = lean_unsigned_to_nat(9u);
v___x_1321_ = lean_unsigned_to_nat(675u);
v___x_1322_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__3));
v___x_1323_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__2));
v___x_1324_ = l_mkPanicMessageWithDecl(v___x_1323_, v___x_1322_, v___x_1321_, v___x_1320_, v___x_1319_);
return v___x_1324_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Code_toMono___closed__5(void){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1325_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_1326_ = lean_unsigned_to_nat(27u);
v___x_1327_ = lean_unsigned_to_nat(319u);
v___x_1328_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__0));
v___x_1329_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1330_ = l_mkPanicMessageWithDecl(v___x_1329_, v___x_1328_, v___x_1327_, v___x_1326_, v___x_1325_);
return v___x_1330_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_trivialStructToMono___closed__1(void){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; 
v___x_1388_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_1389_ = lean_unsigned_to_nat(2u);
v___x_1390_ = lean_unsigned_to_nat(302u);
v___x_1391_ = ((lean_object*)(l_Lean_Compiler_LCNF_trivialStructToMono___closed__0));
v___x_1392_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1393_ = l_mkPanicMessageWithDecl(v___x_1392_, v___x_1391_, v___x_1390_, v___x_1389_, v___x_1388_);
return v___x_1393_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_trivialStructToMono___closed__3(void){
_start:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1395_ = ((lean_object*)(l_Lean_Compiler_LCNF_trivialStructToMono___closed__2));
v___x_1396_ = lean_unsigned_to_nat(2u);
v___x_1397_ = lean_unsigned_to_nat(304u);
v___x_1398_ = ((lean_object*)(l_Lean_Compiler_LCNF_trivialStructToMono___closed__0));
v___x_1399_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1400_ = l_mkPanicMessageWithDecl(v___x_1399_, v___x_1398_, v___x_1397_, v___x_1396_, v___x_1395_);
return v___x_1400_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_trivialStructToMono___closed__5(void){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1402_ = ((lean_object*)(l_Lean_Compiler_LCNF_trivialStructToMono___closed__4));
v___x_1403_ = lean_unsigned_to_nat(2u);
v___x_1404_ = lean_unsigned_to_nat(305u);
v___x_1405_ = ((lean_object*)(l_Lean_Compiler_LCNF_trivialStructToMono___closed__0));
v___x_1406_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1407_ = l_mkPanicMessageWithDecl(v___x_1406_, v___x_1405_, v___x_1404_, v___x_1403_, v___x_1402_);
return v___x_1407_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3(void){
_start:
{
lean_object* v___x_1408_; 
v___x_1408_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_1408_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_trivialStructToMono___closed__6(void){
_start:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; 
v___x_1409_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_1410_ = lean_unsigned_to_nat(41u);
v___x_1411_ = lean_unsigned_to_nat(303u);
v___x_1412_ = ((lean_object*)(l_Lean_Compiler_LCNF_trivialStructToMono___closed__0));
v___x_1413_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1414_ = l_mkPanicMessageWithDecl(v___x_1413_, v___x_1412_, v___x_1411_, v___x_1410_, v___x_1409_);
return v___x_1414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_trivialStructToMono(lean_object* v_info_1415_, lean_object* v_c_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_){
_start:
{
lean_object* v_discr_1423_; lean_object* v_alts_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1487_; 
v_discr_1423_ = lean_ctor_get(v_c_1416_, 2);
v_alts_1424_ = lean_ctor_get(v_c_1416_, 3);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_c_1416_);
if (v_isSharedCheck_1487_ == 0)
{
lean_object* v_unused_1488_; lean_object* v_unused_1489_; 
v_unused_1488_ = lean_ctor_get(v_c_1416_, 1);
lean_dec(v_unused_1488_);
v_unused_1489_ = lean_ctor_get(v_c_1416_, 0);
lean_dec(v_unused_1489_);
v___x_1426_ = v_c_1416_;
v_isShared_1427_ = v_isSharedCheck_1487_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_alts_1424_);
lean_inc(v_discr_1423_);
lean_dec(v_c_1416_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1487_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; uint8_t v___x_1430_; 
v___x_1428_ = lean_array_get_size(v_alts_1424_);
v___x_1429_ = lean_unsigned_to_nat(1u);
v___x_1430_ = lean_nat_dec_eq(v___x_1428_, v___x_1429_);
if (v___x_1430_ == 0)
{
lean_object* v___x_1431_; 
lean_del_object(v___x_1426_);
lean_dec_ref(v_alts_1424_);
lean_dec(v_discr_1423_);
v___x_1431_ = lean_obj_once(&l_Lean_Compiler_LCNF_trivialStructToMono___closed__1, &l_Lean_Compiler_LCNF_trivialStructToMono___closed__1_once, _init_l_Lean_Compiler_LCNF_trivialStructToMono___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1431_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
}
else
{
lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1434_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_1435_ = lean_unsigned_to_nat(0u);
v___x_1436_ = lean_array_get(v___x_1434_, v_alts_1424_, v___x_1435_);
lean_dec_ref(v_alts_1424_);
if (lean_obj_tag(v___x_1436_) == 0)
{
lean_object* v_ctorName_1437_; lean_object* v_params_1438_; lean_object* v_code_1439_; lean_object* v_ctorName_1440_; lean_object* v_fieldIdx_1441_; uint8_t v___x_1442_; 
v_ctorName_1437_ = lean_ctor_get(v___x_1436_, 0);
lean_inc(v_ctorName_1437_);
v_params_1438_ = lean_ctor_get(v___x_1436_, 1);
lean_inc_ref(v_params_1438_);
v_code_1439_ = lean_ctor_get(v___x_1436_, 2);
lean_inc_ref(v_code_1439_);
lean_dec_ref_known(v___x_1436_, 3);
v_ctorName_1440_ = lean_ctor_get(v_info_1415_, 0);
v_fieldIdx_1441_ = lean_ctor_get(v_info_1415_, 2);
v___x_1442_ = lean_name_eq(v_ctorName_1437_, v_ctorName_1440_);
lean_dec(v_ctorName_1437_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; 
lean_dec_ref(v_code_1439_);
lean_dec_ref(v_params_1438_);
lean_del_object(v___x_1426_);
lean_dec(v_discr_1423_);
v___x_1443_ = lean_obj_once(&l_Lean_Compiler_LCNF_trivialStructToMono___closed__3, &l_Lean_Compiler_LCNF_trivialStructToMono___closed__3_once, _init_l_Lean_Compiler_LCNF_trivialStructToMono___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1443_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
}
else
{
lean_object* v___x_1446_; uint8_t v___x_1447_; 
v___x_1446_ = lean_array_get_size(v_params_1438_);
v___x_1447_ = lean_nat_dec_lt(v_fieldIdx_1441_, v___x_1446_);
if (v___x_1447_ == 0)
{
lean_object* v___x_1448_; 
lean_dec_ref(v_code_1439_);
lean_dec_ref(v_params_1438_);
lean_del_object(v___x_1426_);
lean_dec(v_discr_1423_);
v___x_1448_ = lean_obj_once(&l_Lean_Compiler_LCNF_trivialStructToMono___closed__5, &l_Lean_Compiler_LCNF_trivialStructToMono___closed__5_once, _init_l_Lean_Compiler_LCNF_trivialStructToMono___closed__5);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1448_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
}
else
{
uint8_t v___x_1451_; lean_object* v___x_1452_; lean_object* v_p_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; 
v___x_1451_ = 0;
v___x_1452_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
v_p_1453_ = lean_array_get(v___x_1452_, v_params_1438_, v_fieldIdx_1441_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_1451_, v_params_1438_, v_a_1419_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
lean_dec_ref(v_params_1438_);
if (v___y_1455_ == 0)
{
lean_object* v_fvarId_1456_; lean_object* v_binderName_1457_; lean_object* v_type_1458_; lean_object* v___y_1459_; uint8_t v___y_1460_; 
lean_dec(v___y_1454_);
v_fvarId_1456_ = lean_ctor_get(v_p_1453_, 0);
lean_inc(v_fvarId_1456_);
v_binderName_1457_ = lean_ctor_get(v_p_1453_, 1);
lean_inc(v_binderName_1457_);
v_type_1458_ = lean_ctor_get(v_p_1453_, 2);
lean_inc_ref(v_type_1458_);
lean_dec(v_p_1453_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_type_1458_, v_a_1420_, v_a_1421_);
v___y_1459_ = _res.v0;
v___y_1460_ = _res.v1;
}
lean_dec_ref(v_type_1458_);
if (v___y_1460_ == 0)
{
lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1464_; 
v___x_1461_ = ((lean_object*)(l_Lean_Compiler_LCNF_ctorAppToMono___closed__0));
v___x_1462_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1462_, 0, v_discr_1423_);
lean_ctor_set(v___x_1462_, 1, v___x_1461_);
if (v_isShared_1427_ == 0)
{
lean_ctor_set(v___x_1426_, 3, v___x_1462_);
lean_ctor_set(v___x_1426_, 2, v___y_1459_);
lean_ctor_set(v___x_1426_, 1, v_binderName_1457_);
lean_ctor_set(v___x_1426_, 0, v_fvarId_1456_);
v___x_1464_ = v___x_1426_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v_fvarId_1456_);
lean_ctor_set(v_reuseFailAlloc_1481_, 1, v_binderName_1457_);
lean_ctor_set(v_reuseFailAlloc_1481_, 2, v___y_1459_);
lean_ctor_set(v_reuseFailAlloc_1481_, 3, v___x_1462_);
v___x_1464_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
lean_object* v___x_1465_; lean_object* v_lctx_1466_; lean_object* v_nextIdx_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1480_; 
v___x_1465_ = lean_st_ref_take(v_a_1419_);
v_lctx_1466_ = lean_ctor_get(v___x_1465_, 0);
v_nextIdx_1467_ = lean_ctor_get(v___x_1465_, 1);
v_isSharedCheck_1480_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1480_ == 0)
{
v___x_1469_ = v___x_1465_;
v_isShared_1470_ = v_isSharedCheck_1480_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_nextIdx_1467_);
lean_inc(v_lctx_1466_);
lean_dec(v___x_1465_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1480_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1471_; lean_object* v___x_1473_; 
lean_inc_ref(v___x_1464_);
v___x_1471_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_1451_, v_lctx_1466_, v___x_1464_);
if (v_isShared_1470_ == 0)
{
lean_ctor_set(v___x_1469_, 0, v___x_1471_);
v___x_1473_ = v___x_1469_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v___x_1471_);
lean_ctor_set(v_reuseFailAlloc_1479_, 1, v_nextIdx_1467_);
v___x_1473_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
lean_object* v___x_1474_; lean_object* v___y_1475_; uint8_t v___y_1476_; 
v___x_1474_ = lean_st_ref_put(v_a_1419_, v___x_1473_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_1439_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
if (v___y_1476_ == 0)
{
lean_object* v___x_1477_; uint8_t v_tag_1478_; 
v___x_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1464_);
lean_ctor_set(v___x_1477_, 1, v___y_1475_);
v_tag_1478_ = 0;
struct lean_results_1 _res = {v___x_1477_, v_tag_1478_};
return _res;
}
else
{
lean_dec_ref(v___x_1464_);
struct lean_results_1 _res = {v___y_1475_, v___y_1476_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1482_; 
lean_dec(v_binderName_1457_);
lean_dec(v_fvarId_1456_);
lean_dec_ref(v_code_1439_);
lean_del_object(v___x_1426_);
lean_dec(v_discr_1423_);
v_tag_1482_ = 1;
struct lean_results_1 _res = {v___y_1459_, v_tag_1482_};
return _res;
}
}
else
{
uint8_t v_tag_1483_; 
lean_dec(v_p_1453_);
lean_dec_ref(v_code_1439_);
lean_del_object(v___x_1426_);
lean_dec(v_discr_1423_);
v_tag_1483_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1483_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1484_; 
lean_dec(v___x_1436_);
lean_del_object(v___x_1426_);
lean_dec(v_discr_1423_);
v___x_1484_ = lean_obj_once(&l_Lean_Compiler_LCNF_trivialStructToMono___closed__6, &l_Lean_Compiler_LCNF_trivialStructToMono___closed__6_once, _init_l_Lean_Compiler_LCNF_trivialStructToMono___closed__6);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1484_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__4(size_t v_sz_1490_, size_t v_i_1491_, lean_object* v_bs_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
uint8_t v___x_1499_; 
v___x_1499_ = lean_usize_dec_lt(v_i_1491_, v_sz_1490_);
if (v___x_1499_ == 0)
{
uint8_t v_tag_1500_; 
v_tag_1500_ = 0;
struct lean_results_1 _res = {v_bs_1492_, v_tag_1500_};
return _res;
}
else
{
lean_object* v_v_1501_; lean_object* v___x_1502_; lean_object* v_bs_x27_1503_; lean_object* v_a_1505_; 
v_v_1501_ = lean_array_uget(v_bs_1492_, v_i_1491_);
v___x_1502_ = lean_unsigned_to_nat(0u);
v_bs_x27_1503_ = lean_array_uset(v_bs_1492_, v_i_1491_, v___x_1502_);
if (lean_obj_tag(v_v_1501_) == 0)
{
lean_object* v_params_1511_; lean_object* v_code_1512_; uint8_t v___x_1513_; size_t v_sz_1514_; size_t v___x_1515_; lean_object* v___y_1516_; uint8_t v___y_1517_; 
v_params_1511_ = lean_ctor_get(v_v_1501_, 1);
v_code_1512_ = lean_ctor_get(v_v_1501_, 2);
v___x_1513_ = 0;
v_sz_1514_ = lean_array_size(v_params_1511_);
v___x_1515_ = ((size_t)0ULL);
lean_inc_ref(v_params_1511_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___redArg(v_sz_1514_, v___x_1515_, v_params_1511_, v___y_1493_, v___y_1495_, v___y_1496_, v___y_1497_);
v___y_1516_ = _res.v0;
v___y_1517_ = _res.v1;
}
if (v___y_1517_ == 0)
{
lean_object* v___y_1518_; uint8_t v___y_1519_; 
lean_inc_ref(v_code_1512_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_1512_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_);
v___y_1518_ = _res.v0;
v___y_1519_ = _res.v1;
}
if (v___y_1519_ == 0)
{
lean_object* v___x_1520_; 
v___x_1520_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltImp(v___x_1513_, v_v_1501_, v___y_1516_, v___y_1518_);
v_a_1505_ = v___x_1520_;
goto v___jp_1504_;
}
else
{
uint8_t v_tag_1521_; 
lean_dec(v___y_1516_);
lean_dec_ref_known(v_v_1501_, 3);
lean_dec_ref(v_bs_x27_1503_);
v_tag_1521_ = 1;
struct lean_results_1 _res = {v___y_1518_, v_tag_1521_};
return _res;
}
}
else
{
lean_dec_ref_known(v_v_1501_, 3);
lean_dec_ref(v_bs_x27_1503_);
struct lean_results_1 _res = {v___y_1516_, v___y_1517_};
return _res;
}
}
else
{
lean_object* v_code_1522_; lean_object* v___y_1523_; uint8_t v___y_1524_; 
v_code_1522_ = lean_ctor_get(v_v_1501_, 0);
lean_inc_ref(v_code_1522_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_1522_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_);
v___y_1523_ = _res.v0;
v___y_1524_ = _res.v1;
}
if (v___y_1524_ == 0)
{
lean_object* v___x_1525_; 
v___x_1525_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_1501_, v___y_1523_);
v_a_1505_ = v___x_1525_;
goto v___jp_1504_;
}
else
{
uint8_t v_tag_1526_; 
lean_dec_ref_known(v_v_1501_, 1);
lean_dec_ref(v_bs_x27_1503_);
v_tag_1526_ = 1;
struct lean_results_1 _res = {v___y_1523_, v_tag_1526_};
return _res;
}
}
v___jp_1504_:
{
size_t v___x_1506_; size_t v___x_1507_; lean_object* v___x_1508_; 
v___x_1506_ = ((size_t)1ULL);
v___x_1507_ = lean_usize_add(v_i_1491_, v___x_1506_);
v___x_1508_ = lean_array_uset(v_bs_x27_1503_, v_i_1491_, v_a_1505_);
v_i_1491_ = v___x_1507_;
v_bs_1492_ = v___x_1508_;
goto _start;
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__2(void){
_start:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1531_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__1));
v___x_1532_ = lean_unsigned_to_nat(70u);
v___x_1533_ = lean_unsigned_to_nat(375u);
v___x_1534_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__0));
v___x_1535_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1536_ = l_mkPanicMessageWithDecl(v___x_1535_, v___x_1534_, v___x_1533_, v___x_1532_, v___x_1531_);
return v___x_1536_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6(lean_object* v___x_1537_, uint8_t v___x_1538_, size_t v_sz_1539_, size_t v_i_1540_, lean_object* v_bs_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
uint8_t v___x_1548_; 
v___x_1548_ = lean_usize_dec_lt(v_i_1540_, v_sz_1539_);
if (v___x_1548_ == 0)
{
uint8_t v_tag_1549_; 
v_tag_1549_ = 0;
struct lean_results_1 _res = {v_bs_1541_, v_tag_1549_};
return _res;
}
else
{
lean_object* v_v_1550_; lean_object* v___x_1551_; lean_object* v_bs_x27_1552_; lean_object* v_a_1554_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; 
v_v_1550_ = lean_array_uget(v_bs_1541_, v_i_1540_);
v___x_1551_ = lean_unsigned_to_nat(0u);
v_bs_x27_1552_ = lean_array_uset(v_bs_1541_, v_i_1540_, v___x_1551_);
if (lean_obj_tag(v_v_1550_) == 0)
{
lean_object* v_ctorName_1570_; lean_object* v_params_1571_; lean_object* v_code_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1596_; 
v_ctorName_1570_ = lean_ctor_get(v_v_1550_, 0);
v_params_1571_ = lean_ctor_get(v_v_1550_, 1);
v_code_1572_ = lean_ctor_get(v_v_1550_, 2);
v_isSharedCheck_1596_ = !lean_is_exclusive(v_v_1550_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1574_ = v_v_1550_;
v_isShared_1575_ = v_isSharedCheck_1596_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_code_1572_);
lean_inc(v_params_1571_);
lean_inc(v_ctorName_1570_);
lean_dec(v_v_1550_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1596_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1576_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__4));
v___x_1577_ = l_Lean_Name_append(v_ctorName_1570_, v___x_1576_);
v___x_1578_ = l_Lean_Environment_find_x3f(v___x_1537_, v___x_1577_, v___x_1538_);
if (lean_obj_tag(v___x_1578_) == 1)
{
lean_object* v_val_1579_; 
v_val_1579_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_val_1579_);
lean_dec_ref_known(v___x_1578_, 1);
if (lean_obj_tag(v_val_1579_) == 6)
{
lean_object* v_val_1580_; lean_object* v_toConstantVal_1581_; lean_object* v_numParams_1582_; lean_object* v_numFields_1583_; lean_object* v_type_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___y_1587_; uint8_t v___y_1588_; 
v_val_1580_ = lean_ctor_get(v_val_1579_, 0);
lean_inc_ref(v_val_1580_);
lean_dec_ref_known(v_val_1579_, 1);
v_toConstantVal_1581_ = lean_ctor_get(v_val_1580_, 0);
lean_inc_ref(v_toConstantVal_1581_);
v_numParams_1582_ = lean_ctor_get(v_val_1580_, 3);
lean_inc(v_numParams_1582_);
v_numFields_1583_ = lean_ctor_get(v_val_1580_, 4);
lean_inc(v_numFields_1583_);
lean_dec_ref(v_val_1580_);
v_type_1584_ = lean_ctor_get(v_toConstantVal_1581_, 2);
lean_inc_ref(v_type_1584_);
lean_dec_ref(v_toConstantVal_1581_);
v___x_1585_ = lean_array_get_size(v_params_1571_);
v___x_1586_ = lean_nat_sub(v_numFields_1583_, v___x_1585_);
lean_dec(v_numFields_1583_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFieldParamsForComputedFields(v_type_1584_, v_numParams_1582_, v___x_1586_, v_params_1571_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_);
v___y_1587_ = _res.v0;
v___y_1588_ = _res.v1;
}
lean_dec_ref(v_params_1571_);
lean_dec(v___x_1586_);
lean_dec(v_numParams_1582_);
if (v___y_1588_ == 0)
{
lean_object* v___y_1589_; uint8_t v___y_1590_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_1572_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_);
v___y_1589_ = _res.v0;
v___y_1590_ = _res.v1;
}
if (v___y_1590_ == 0)
{
lean_object* v___x_1592_; 
if (v_isShared_1575_ == 0)
{
lean_ctor_set(v___x_1574_, 2, v___y_1589_);
lean_ctor_set(v___x_1574_, 1, v___y_1587_);
lean_ctor_set(v___x_1574_, 0, v___x_1577_);
v___x_1592_ = v___x_1574_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v___x_1577_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v___y_1587_);
lean_ctor_set(v_reuseFailAlloc_1593_, 2, v___y_1589_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
v_a_1554_ = v___x_1592_;
goto v___jp_1553_;
}
}
else
{
uint8_t v_tag_1594_; 
lean_dec(v___y_1587_);
lean_dec(v___x_1577_);
lean_del_object(v___x_1574_);
lean_dec_ref(v_bs_x27_1552_);
v_tag_1594_ = 1;
struct lean_results_1 _res = {v___y_1589_, v_tag_1594_};
return _res;
}
}
else
{
uint8_t v_tag_1595_; 
lean_dec(v___x_1577_);
lean_del_object(v___x_1574_);
lean_dec_ref(v_code_1572_);
lean_dec_ref(v_bs_x27_1552_);
v_tag_1595_ = 1;
struct lean_results_1 _res = {v___y_1587_, v_tag_1595_};
return _res;
}
}
else
{
lean_dec(v_val_1579_);
lean_dec(v___x_1577_);
lean_del_object(v___x_1574_);
lean_dec_ref(v_code_1572_);
lean_dec_ref(v_params_1571_);
v___y_1561_ = v___y_1542_;
v___y_1562_ = v___y_1543_;
v___y_1563_ = v___y_1544_;
v___y_1564_ = v___y_1545_;
v___y_1565_ = v___y_1546_;
goto v___jp_1560_;
}
}
else
{
lean_dec(v___x_1578_);
lean_dec(v___x_1577_);
lean_del_object(v___x_1574_);
lean_dec_ref(v_code_1572_);
lean_dec_ref(v_params_1571_);
v___y_1561_ = v___y_1542_;
v___y_1562_ = v___y_1543_;
v___y_1563_ = v___y_1544_;
v___y_1564_ = v___y_1545_;
v___y_1565_ = v___y_1546_;
goto v___jp_1560_;
}
}
}
else
{
lean_object* v_code_1597_; lean_object* v___y_1598_; uint8_t v___y_1599_; 
v_code_1597_ = lean_ctor_get(v_v_1550_, 0);
lean_inc_ref(v_code_1597_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_1597_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_);
v___y_1598_ = _res.v0;
v___y_1599_ = _res.v1;
}
if (v___y_1599_ == 0)
{
lean_object* v___x_1600_; 
v___x_1600_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_1550_, v___y_1598_);
v_a_1554_ = v___x_1600_;
goto v___jp_1553_;
}
else
{
uint8_t v_tag_1601_; 
lean_dec_ref_known(v_v_1550_, 1);
lean_dec_ref(v_bs_x27_1552_);
v_tag_1601_ = 1;
struct lean_results_1 _res = {v___y_1598_, v_tag_1601_};
return _res;
}
}
v___jp_1553_:
{
size_t v___x_1555_; size_t v___x_1556_; lean_object* v___x_1557_; 
v___x_1555_ = ((size_t)1ULL);
v___x_1556_ = lean_usize_add(v_i_1540_, v___x_1555_);
v___x_1557_ = lean_array_uset(v_bs_x27_1552_, v_i_1540_, v_a_1554_);
v_i_1540_ = v___x_1556_;
v_bs_1541_ = v___x_1557_;
goto _start;
}
v___jp_1560_:
{
lean_object* v___x_1566_; lean_object* v___y_1567_; uint8_t v___y_1568_; 
v___x_1566_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__2, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5(v___x_1566_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1567_ = _res.v0;
v___y_1568_ = _res.v1;
}
if (v___y_1568_ == 0)
{
v_a_1554_ = v___y_1567_;
goto v___jp_1553_;
}
else
{
uint8_t v_tag_1569_; 
lean_dec_ref(v_bs_x27_1552_);
v_tag_1569_ = 1;
struct lean_results_1 _res = {v___y_1567_, v_tag_1569_};
return _res;
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__1(void){
_start:
{
lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1603_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_1604_ = lean_unsigned_to_nat(2u);
v___x_1605_ = lean_unsigned_to_nat(291u);
v___x_1606_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__0));
v___x_1607_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1608_ = l_mkPanicMessageWithDecl(v___x_1607_, v___x_1606_, v___x_1605_, v___x_1604_, v___x_1603_);
return v___x_1608_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5(void){
_start:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1613_ = lean_box(0);
v___x_1614_ = lean_unsigned_to_nat(2u);
v___x_1615_ = lean_mk_empty_array_with_capacity(v___x_1614_);
v___x_1616_ = lean_array_push(v___x_1615_, v___x_1613_);
return v___x_1616_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__5(void){
_start:
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; 
v___x_1617_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_1618_ = lean_unsigned_to_nat(34u);
v___x_1619_ = lean_unsigned_to_nat(292u);
v___x_1620_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__0));
v___x_1621_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1622_ = l_mkPanicMessageWithDecl(v___x_1621_, v___x_1620_, v___x_1619_, v___x_1618_, v___x_1617_);
return v___x_1622_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesTaskToMono___redArg(lean_object* v_c_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_){
_start:
{
lean_object* v_discr_1630_; lean_object* v_alts_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1690_; 
v_discr_1630_ = lean_ctor_get(v_c_1623_, 2);
v_alts_1631_ = lean_ctor_get(v_c_1623_, 3);
v_isSharedCheck_1690_ = !lean_is_exclusive(v_c_1623_);
if (v_isSharedCheck_1690_ == 0)
{
lean_object* v_unused_1691_; lean_object* v_unused_1692_; 
v_unused_1691_ = lean_ctor_get(v_c_1623_, 1);
lean_dec(v_unused_1691_);
v_unused_1692_ = lean_ctor_get(v_c_1623_, 0);
lean_dec(v_unused_1692_);
v___x_1633_ = v_c_1623_;
v_isShared_1634_ = v_isSharedCheck_1690_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_alts_1631_);
lean_inc(v_discr_1630_);
lean_dec(v_c_1623_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1690_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; uint8_t v___x_1637_; 
v___x_1635_ = lean_array_get_size(v_alts_1631_);
v___x_1636_ = lean_unsigned_to_nat(1u);
v___x_1637_ = lean_nat_dec_eq(v___x_1635_, v___x_1636_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; 
lean_del_object(v___x_1633_);
lean_dec_ref(v_alts_1631_);
lean_dec(v_discr_1630_);
v___x_1638_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1638_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_);
}
else
{
lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; 
v___x_1641_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_1642_ = lean_unsigned_to_nat(0u);
v___x_1643_ = lean_array_get(v___x_1641_, v_alts_1631_, v___x_1642_);
lean_dec_ref(v_alts_1631_);
if (lean_obj_tag(v___x_1643_) == 0)
{
lean_object* v_params_1644_; lean_object* v_code_1645_; lean_object* v___x_1647_; uint8_t v_isShared_1648_; uint8_t v_isSharedCheck_1685_; 
v_params_1644_ = lean_ctor_get(v___x_1643_, 1);
v_code_1645_ = lean_ctor_get(v___x_1643_, 2);
v_isSharedCheck_1685_ = !lean_is_exclusive(v___x_1643_);
if (v_isSharedCheck_1685_ == 0)
{
lean_object* v_unused_1686_; 
v_unused_1686_ = lean_ctor_get(v___x_1643_, 0);
lean_dec(v_unused_1686_);
v___x_1647_ = v___x_1643_;
v_isShared_1648_ = v_isSharedCheck_1685_;
goto v_resetjp_1646_;
}
else
{
lean_inc(v_code_1645_);
lean_inc(v_params_1644_);
lean_dec(v___x_1643_);
v___x_1647_ = lean_box(0);
v_isShared_1648_ = v_isSharedCheck_1685_;
goto v_resetjp_1646_;
}
v_resetjp_1646_:
{
uint8_t v___x_1649_; lean_object* v___x_1650_; lean_object* v___y_1651_; uint8_t v___y_1652_; 
v___x_1649_ = 0;
v___x_1650_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_1649_, v_params_1644_, v_a_1626_);
v___y_1651_ = _res.v0;
v___y_1652_ = _res.v1;
}
if (v___y_1652_ == 0)
{
lean_object* v___x_1653_; lean_object* v_fvarId_1654_; lean_object* v_binderName_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1663_; 
lean_dec(v___y_1651_);
v___x_1653_ = lean_array_get(v___x_1650_, v_params_1644_, v___x_1642_);
lean_dec_ref(v_params_1644_);
v_fvarId_1654_ = lean_ctor_get(v___x_1653_, 0);
lean_inc(v_fvarId_1654_);
v_binderName_1655_ = lean_ctor_get(v___x_1653_, 1);
lean_inc(v_binderName_1655_);
lean_dec(v___x_1653_);
v___x_1656_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_1657_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__4));
v___x_1658_ = lean_box(0);
v___x_1659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1659_, 0, v_discr_1630_);
v___x_1660_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5, &l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5_once, _init_l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5);
v___x_1661_ = lean_array_push(v___x_1660_, v___x_1659_);
if (v_isShared_1648_ == 0)
{
lean_ctor_set_tag(v___x_1647_, 3);
lean_ctor_set(v___x_1647_, 2, v___x_1661_);
lean_ctor_set(v___x_1647_, 1, v___x_1658_);
lean_ctor_set(v___x_1647_, 0, v___x_1657_);
v___x_1663_ = v___x_1647_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v___x_1657_);
lean_ctor_set(v_reuseFailAlloc_1683_, 1, v___x_1658_);
lean_ctor_set(v_reuseFailAlloc_1683_, 2, v___x_1661_);
v___x_1663_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
lean_object* v___x_1665_; 
if (v_isShared_1634_ == 0)
{
lean_ctor_set(v___x_1633_, 3, v___x_1663_);
lean_ctor_set(v___x_1633_, 2, v___x_1656_);
lean_ctor_set(v___x_1633_, 1, v_binderName_1655_);
lean_ctor_set(v___x_1633_, 0, v_fvarId_1654_);
v___x_1665_ = v___x_1633_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1682_; 
v_reuseFailAlloc_1682_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1682_, 0, v_fvarId_1654_);
lean_ctor_set(v_reuseFailAlloc_1682_, 1, v_binderName_1655_);
lean_ctor_set(v_reuseFailAlloc_1682_, 2, v___x_1656_);
lean_ctor_set(v_reuseFailAlloc_1682_, 3, v___x_1663_);
v___x_1665_ = v_reuseFailAlloc_1682_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
lean_object* v___x_1666_; lean_object* v_lctx_1667_; lean_object* v_nextIdx_1668_; lean_object* v___x_1670_; uint8_t v_isShared_1671_; uint8_t v_isSharedCheck_1681_; 
v___x_1666_ = lean_st_ref_take(v_a_1626_);
v_lctx_1667_ = lean_ctor_get(v___x_1666_, 0);
v_nextIdx_1668_ = lean_ctor_get(v___x_1666_, 1);
v_isSharedCheck_1681_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1670_ = v___x_1666_;
v_isShared_1671_ = v_isSharedCheck_1681_;
goto v_resetjp_1669_;
}
else
{
lean_inc(v_nextIdx_1668_);
lean_inc(v_lctx_1667_);
lean_dec(v___x_1666_);
v___x_1670_ = lean_box(0);
v_isShared_1671_ = v_isSharedCheck_1681_;
goto v_resetjp_1669_;
}
v_resetjp_1669_:
{
lean_object* v___x_1672_; lean_object* v___x_1674_; 
lean_inc_ref(v___x_1665_);
v___x_1672_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_1649_, v_lctx_1667_, v___x_1665_);
if (v_isShared_1671_ == 0)
{
lean_ctor_set(v___x_1670_, 0, v___x_1672_);
v___x_1674_ = v___x_1670_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___x_1672_);
lean_ctor_set(v_reuseFailAlloc_1680_, 1, v_nextIdx_1668_);
v___x_1674_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
lean_object* v___x_1675_; lean_object* v___y_1676_; uint8_t v___y_1677_; 
v___x_1675_ = lean_st_ref_put(v_a_1626_, v___x_1674_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_1645_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_);
v___y_1676_ = _res.v0;
v___y_1677_ = _res.v1;
}
if (v___y_1677_ == 0)
{
lean_object* v___x_1678_; uint8_t v_tag_1679_; 
v___x_1678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1665_);
lean_ctor_set(v___x_1678_, 1, v___y_1676_);
v_tag_1679_ = 0;
struct lean_results_1 _res = {v___x_1678_, v_tag_1679_};
return _res;
}
else
{
lean_dec_ref(v___x_1665_);
struct lean_results_1 _res = {v___y_1676_, v___y_1677_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1684_; 
lean_del_object(v___x_1647_);
lean_dec_ref(v_code_1645_);
lean_dec_ref(v_params_1644_);
lean_del_object(v___x_1633_);
lean_dec(v_discr_1630_);
v_tag_1684_ = 1;
struct lean_results_1 _res = {v___y_1651_, v_tag_1684_};
return _res;
}
}
}
else
{
lean_object* v___x_1687_; 
lean_dec(v___x_1643_);
lean_del_object(v___x_1633_);
lean_dec(v_discr_1630_);
v___x_1687_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__5, &l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__5_once, _init_l_Lean_Compiler_LCNF_casesTaskToMono___redArg___closed__5);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1687_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_);
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__1(void){
_start:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1694_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_1695_ = lean_unsigned_to_nat(2u);
v___x_1696_ = lean_unsigned_to_nat(271u);
v___x_1697_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__0));
v___x_1698_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1699_ = l_mkPanicMessageWithDecl(v___x_1698_, v___x_1697_, v___x_1696_, v___x_1695_, v___x_1694_);
return v___x_1699_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__8(void){
_start:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
v___x_1706_ = lean_box(0);
v___x_1707_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__7));
v___x_1708_ = l_Lean_Expr_const___override(v___x_1707_, v___x_1706_);
return v___x_1708_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__9(void){
_start:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1709_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_1710_ = lean_unsigned_to_nat(34u);
v___x_1711_ = lean_unsigned_to_nat(272u);
v___x_1712_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__0));
v___x_1713_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1714_ = l_mkPanicMessageWithDecl(v___x_1713_, v___x_1712_, v___x_1711_, v___x_1710_, v___x_1709_);
return v___x_1714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesThunkToMono___redArg(lean_object* v_c_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_){
_start:
{
lean_object* v_discr_1722_; lean_object* v_alts_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; uint8_t v___x_1726_; 
v_discr_1722_ = lean_ctor_get(v_c_1715_, 2);
v_alts_1723_ = lean_ctor_get(v_c_1715_, 3);
v___x_1724_ = lean_array_get_size(v_alts_1723_);
v___x_1725_ = lean_unsigned_to_nat(1u);
v___x_1726_ = lean_nat_dec_eq(v___x_1724_, v___x_1725_);
if (v___x_1726_ == 0)
{
lean_object* v___x_1727_; 
v___x_1727_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1727_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_);
}
else
{
lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
v___x_1730_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_1731_ = lean_unsigned_to_nat(0u);
v___x_1732_ = lean_array_get(v___x_1730_, v_alts_1723_, v___x_1731_);
if (lean_obj_tag(v___x_1732_) == 0)
{
lean_object* v_params_1733_; lean_object* v_code_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1792_; 
v_params_1733_ = lean_ctor_get(v___x_1732_, 1);
v_code_1734_ = lean_ctor_get(v___x_1732_, 2);
v_isSharedCheck_1792_ = !lean_is_exclusive(v___x_1732_);
if (v_isSharedCheck_1792_ == 0)
{
lean_object* v_unused_1793_; 
v_unused_1793_ = lean_ctor_get(v___x_1732_, 0);
lean_dec(v_unused_1793_);
v___x_1736_ = v___x_1732_;
v_isShared_1737_ = v_isSharedCheck_1792_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_code_1734_);
lean_inc(v_params_1733_);
lean_dec(v___x_1732_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1792_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
uint8_t v___x_1738_; lean_object* v___x_1739_; lean_object* v___y_1740_; uint8_t v___y_1741_; 
v___x_1738_ = 0;
v___x_1739_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_1738_, v_params_1733_, v_a_1718_);
v___y_1740_ = _res.v0;
v___y_1741_ = _res.v1;
}
if (v___y_1741_ == 0)
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1749_; 
lean_dec(v___y_1740_);
v___x_1742_ = lean_array_get(v___x_1739_, v_params_1733_, v___x_1731_);
lean_dec_ref(v_params_1733_);
v___x_1743_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__3));
v___x_1744_ = lean_box(0);
lean_inc(v_discr_1722_);
v___x_1745_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1745_, 0, v_discr_1722_);
v___x_1746_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5, &l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5_once, _init_l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5);
v___x_1747_ = lean_array_push(v___x_1746_, v___x_1745_);
if (v_isShared_1737_ == 0)
{
lean_ctor_set_tag(v___x_1736_, 3);
lean_ctor_set(v___x_1736_, 2, v___x_1747_);
lean_ctor_set(v___x_1736_, 1, v___x_1744_);
lean_ctor_set(v___x_1736_, 0, v___x_1743_);
v___x_1749_ = v___x_1736_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1790_; 
v_reuseFailAlloc_1790_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1790_, 0, v___x_1743_);
lean_ctor_set(v_reuseFailAlloc_1790_, 1, v___x_1744_);
lean_ctor_set(v_reuseFailAlloc_1790_, 2, v___x_1747_);
v___x_1749_ = v_reuseFailAlloc_1790_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
lean_object* v___x_1750_; lean_object* v___y_1751_; uint8_t v___y_1752_; 
v___x_1750_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__5));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v___x_1750_, v_a_1718_);
v___y_1751_ = _res.v0;
v___y_1752_ = _res.v1;
}
if (v___y_1752_ == 0)
{
lean_object* v___x_1753_; lean_object* v___y_1754_; uint8_t v___y_1755_; 
v___x_1753_ = l_Lean_Compiler_LCNF_anyExpr;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_1738_, v___y_1751_, v___x_1753_, v___x_1749_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_);
v___y_1754_ = _res.v0;
v___y_1755_ = _res.v1;
}
if (v___y_1755_ == 0)
{
lean_object* v___x_1756_; uint8_t v___x_1757_; lean_object* v___y_1758_; uint8_t v___y_1759_; 
v___x_1756_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__8, &l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__8_once, _init_l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__8);
v___x_1757_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxParam(v___x_1738_, v___x_1756_, v___x_1757_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_);
v___y_1758_ = _res.v0;
v___y_1759_ = _res.v1;
}
if (v___y_1759_ == 0)
{
lean_object* v___y_1760_; uint8_t v___y_1761_; 
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_1756_, v___x_1753_, v_a_1719_, v_a_1720_);
v___y_1760_ = _res.v0;
v___y_1761_ = _res.v1;
}
if (v___y_1761_ == 0)
{
lean_object* v_fvarId_1762_; lean_object* v_binderName_1763_; lean_object* v_fvarId_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v_lctx_1771_; lean_object* v_nextIdx_1772_; lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1785_; 
v_fvarId_1762_ = lean_ctor_get(v___x_1742_, 0);
lean_inc(v_fvarId_1762_);
v_binderName_1763_ = lean_ctor_get(v___x_1742_, 1);
lean_inc(v_binderName_1763_);
lean_dec(v___x_1742_);
v_fvarId_1764_ = lean_ctor_get(v___y_1754_, 0);
v___x_1765_ = lean_mk_empty_array_with_capacity(v___x_1725_);
v___x_1766_ = lean_array_push(v___x_1765_, v___y_1758_);
lean_inc(v_fvarId_1764_);
v___x_1767_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1767_, 0, v_fvarId_1764_);
v___x_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1768_, 0, v___y_1754_);
lean_ctor_set(v___x_1768_, 1, v___x_1767_);
v___x_1769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1769_, 0, v_fvarId_1762_);
lean_ctor_set(v___x_1769_, 1, v_binderName_1763_);
lean_ctor_set(v___x_1769_, 2, v___x_1766_);
lean_ctor_set(v___x_1769_, 3, v___y_1760_);
lean_ctor_set(v___x_1769_, 4, v___x_1768_);
v___x_1770_ = lean_st_ref_take(v_a_1718_);
v_lctx_1771_ = lean_ctor_get(v___x_1770_, 0);
v_nextIdx_1772_ = lean_ctor_get(v___x_1770_, 1);
v_isSharedCheck_1785_ = !lean_is_exclusive(v___x_1770_);
if (v_isSharedCheck_1785_ == 0)
{
v___x_1774_ = v___x_1770_;
v_isShared_1775_ = v_isSharedCheck_1785_;
goto v_resetjp_1773_;
}
else
{
lean_inc(v_nextIdx_1772_);
lean_inc(v_lctx_1771_);
lean_dec(v___x_1770_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1785_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
lean_object* v___x_1776_; lean_object* v___x_1778_; 
lean_inc_ref(v___x_1769_);
v___x_1776_ = l_Lean_Compiler_LCNF_LCtx_addFunDecl(v___x_1738_, v_lctx_1771_, v___x_1769_);
if (v_isShared_1775_ == 0)
{
lean_ctor_set(v___x_1774_, 0, v___x_1776_);
v___x_1778_ = v___x_1774_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v___x_1776_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v_nextIdx_1772_);
v___x_1778_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
lean_object* v___x_1779_; lean_object* v___y_1780_; uint8_t v___y_1781_; 
v___x_1779_ = lean_st_ref_put(v_a_1718_, v___x_1778_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_1734_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_);
v___y_1780_ = _res.v0;
v___y_1781_ = _res.v1;
}
if (v___y_1781_ == 0)
{
lean_object* v___x_1782_; uint8_t v_tag_1783_; 
v___x_1782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1782_, 0, v___x_1769_);
lean_ctor_set(v___x_1782_, 1, v___y_1780_);
v_tag_1783_ = 0;
struct lean_results_1 _res = {v___x_1782_, v_tag_1783_};
return _res;
}
else
{
lean_dec_ref_known(v___x_1769_, 5);
struct lean_results_1 _res = {v___y_1780_, v___y_1781_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1786_; 
lean_dec(v___y_1758_);
lean_dec(v___y_1754_);
lean_dec(v___x_1742_);
lean_dec_ref(v_code_1734_);
v_tag_1786_ = 1;
struct lean_results_1 _res = {v___y_1760_, v_tag_1786_};
return _res;
}
}
else
{
uint8_t v_tag_1787_; 
lean_dec(v___y_1754_);
lean_dec(v___x_1742_);
lean_dec_ref(v_code_1734_);
v_tag_1787_ = 1;
struct lean_results_1 _res = {v___y_1758_, v_tag_1787_};
return _res;
}
}
else
{
uint8_t v_tag_1788_; 
lean_dec(v___x_1742_);
lean_dec_ref(v_code_1734_);
v_tag_1788_ = 1;
struct lean_results_1 _res = {v___y_1754_, v_tag_1788_};
return _res;
}
}
else
{
uint8_t v_tag_1789_; 
lean_dec_ref(v___x_1749_);
lean_dec(v___x_1742_);
lean_dec_ref(v_code_1734_);
v_tag_1789_ = 1;
struct lean_results_1 _res = {v___y_1751_, v_tag_1789_};
return _res;
}
}
}
else
{
uint8_t v_tag_1791_; 
lean_del_object(v___x_1736_);
lean_dec_ref(v_code_1734_);
lean_dec_ref(v_params_1733_);
v_tag_1791_ = 1;
struct lean_results_1 _res = {v___y_1740_, v_tag_1791_};
return _res;
}
}
}
else
{
lean_object* v___x_1794_; 
lean_dec(v___x_1732_);
v___x_1794_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__9, &l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__9_once, _init_l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__9);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1794_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_);
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__1(void){
_start:
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1798_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_1799_ = lean_unsigned_to_nat(2u);
v___x_1800_ = lean_unsigned_to_nat(260u);
v___x_1801_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__0));
v___x_1802_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1803_ = l_mkPanicMessageWithDecl(v___x_1802_, v___x_1801_, v___x_1800_, v___x_1799_, v___x_1798_);
return v___x_1803_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__5(void){
_start:
{
lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; 
v___x_1808_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_1809_ = lean_unsigned_to_nat(34u);
v___x_1810_ = lean_unsigned_to_nat(261u);
v___x_1811_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__0));
v___x_1812_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1813_ = l_mkPanicMessageWithDecl(v___x_1812_, v___x_1811_, v___x_1810_, v___x_1809_, v___x_1808_);
return v___x_1813_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg(lean_object* v_c_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_){
_start:
{
lean_object* v_discr_1821_; lean_object* v_alts_1822_; lean_object* v___x_1824_; uint8_t v_isShared_1825_; uint8_t v_isSharedCheck_1881_; 
v_discr_1821_ = lean_ctor_get(v_c_1814_, 2);
v_alts_1822_ = lean_ctor_get(v_c_1814_, 3);
v_isSharedCheck_1881_ = !lean_is_exclusive(v_c_1814_);
if (v_isSharedCheck_1881_ == 0)
{
lean_object* v_unused_1882_; lean_object* v_unused_1883_; 
v_unused_1882_ = lean_ctor_get(v_c_1814_, 1);
lean_dec(v_unused_1882_);
v_unused_1883_ = lean_ctor_get(v_c_1814_, 0);
lean_dec(v_unused_1883_);
v___x_1824_ = v_c_1814_;
v_isShared_1825_ = v_isSharedCheck_1881_;
goto v_resetjp_1823_;
}
else
{
lean_inc(v_alts_1822_);
lean_inc(v_discr_1821_);
lean_dec(v_c_1814_);
v___x_1824_ = lean_box(0);
v_isShared_1825_ = v_isSharedCheck_1881_;
goto v_resetjp_1823_;
}
v_resetjp_1823_:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; uint8_t v___x_1828_; 
v___x_1826_ = lean_array_get_size(v_alts_1822_);
v___x_1827_ = lean_unsigned_to_nat(1u);
v___x_1828_ = lean_nat_dec_eq(v___x_1826_, v___x_1827_);
if (v___x_1828_ == 0)
{
lean_object* v___x_1829_; 
lean_del_object(v___x_1824_);
lean_dec_ref(v_alts_1822_);
lean_dec(v_discr_1821_);
v___x_1829_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1829_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_);
}
else
{
lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; 
v___x_1832_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_1833_ = lean_unsigned_to_nat(0u);
v___x_1834_ = lean_array_get(v___x_1832_, v_alts_1822_, v___x_1833_);
lean_dec_ref(v_alts_1822_);
if (lean_obj_tag(v___x_1834_) == 0)
{
lean_object* v_params_1835_; lean_object* v_code_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1876_; 
v_params_1835_ = lean_ctor_get(v___x_1834_, 1);
v_code_1836_ = lean_ctor_get(v___x_1834_, 2);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___x_1834_);
if (v_isSharedCheck_1876_ == 0)
{
lean_object* v_unused_1877_; 
v_unused_1877_ = lean_ctor_get(v___x_1834_, 0);
lean_dec(v_unused_1877_);
v___x_1838_ = v___x_1834_;
v_isShared_1839_ = v_isSharedCheck_1876_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_code_1836_);
lean_inc(v_params_1835_);
lean_dec(v___x_1834_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1876_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
uint8_t v___x_1840_; lean_object* v___x_1841_; lean_object* v___y_1842_; uint8_t v___y_1843_; 
v___x_1840_ = 0;
v___x_1841_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_1840_, v_params_1835_, v_a_1817_);
v___y_1842_ = _res.v0;
v___y_1843_ = _res.v1;
}
if (v___y_1843_ == 0)
{
lean_object* v___x_1844_; lean_object* v_fvarId_1845_; lean_object* v_binderName_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1854_; 
lean_dec(v___y_1842_);
v___x_1844_ = lean_array_get(v___x_1841_, v_params_1835_, v___x_1833_);
lean_dec_ref(v_params_1835_);
v_fvarId_1845_ = lean_ctor_get(v___x_1844_, 0);
lean_inc(v_fvarId_1845_);
v_binderName_1846_ = lean_ctor_get(v___x_1844_, 1);
lean_inc(v_binderName_1846_);
lean_dec(v___x_1844_);
v___x_1847_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_1848_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__4));
v___x_1849_ = lean_box(0);
v___x_1850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1850_, 0, v_discr_1821_);
v___x_1851_ = lean_mk_empty_array_with_capacity(v___x_1827_);
v___x_1852_ = lean_array_push(v___x_1851_, v___x_1850_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set_tag(v___x_1838_, 3);
lean_ctor_set(v___x_1838_, 2, v___x_1852_);
lean_ctor_set(v___x_1838_, 1, v___x_1849_);
lean_ctor_set(v___x_1838_, 0, v___x_1848_);
v___x_1854_ = v___x_1838_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v___x_1848_);
lean_ctor_set(v_reuseFailAlloc_1874_, 1, v___x_1849_);
lean_ctor_set(v_reuseFailAlloc_1874_, 2, v___x_1852_);
v___x_1854_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
lean_object* v___x_1856_; 
if (v_isShared_1825_ == 0)
{
lean_ctor_set(v___x_1824_, 3, v___x_1854_);
lean_ctor_set(v___x_1824_, 2, v___x_1847_);
lean_ctor_set(v___x_1824_, 1, v_binderName_1846_);
lean_ctor_set(v___x_1824_, 0, v_fvarId_1845_);
v___x_1856_ = v___x_1824_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v_fvarId_1845_);
lean_ctor_set(v_reuseFailAlloc_1873_, 1, v_binderName_1846_);
lean_ctor_set(v_reuseFailAlloc_1873_, 2, v___x_1847_);
lean_ctor_set(v_reuseFailAlloc_1873_, 3, v___x_1854_);
v___x_1856_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
lean_object* v___x_1857_; lean_object* v_lctx_1858_; lean_object* v_nextIdx_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1872_; 
v___x_1857_ = lean_st_ref_take(v_a_1817_);
v_lctx_1858_ = lean_ctor_get(v___x_1857_, 0);
v_nextIdx_1859_ = lean_ctor_get(v___x_1857_, 1);
v_isSharedCheck_1872_ = !lean_is_exclusive(v___x_1857_);
if (v_isSharedCheck_1872_ == 0)
{
v___x_1861_ = v___x_1857_;
v_isShared_1862_ = v_isSharedCheck_1872_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_nextIdx_1859_);
lean_inc(v_lctx_1858_);
lean_dec(v___x_1857_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1872_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
lean_object* v___x_1863_; lean_object* v___x_1865_; 
lean_inc_ref(v___x_1856_);
v___x_1863_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_1840_, v_lctx_1858_, v___x_1856_);
if (v_isShared_1862_ == 0)
{
lean_ctor_set(v___x_1861_, 0, v___x_1863_);
v___x_1865_ = v___x_1861_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v___x_1863_);
lean_ctor_set(v_reuseFailAlloc_1871_, 1, v_nextIdx_1859_);
v___x_1865_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
lean_object* v___x_1866_; lean_object* v___y_1867_; uint8_t v___y_1868_; 
v___x_1866_ = lean_st_ref_put(v_a_1817_, v___x_1865_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_1836_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_);
v___y_1867_ = _res.v0;
v___y_1868_ = _res.v1;
}
if (v___y_1868_ == 0)
{
lean_object* v___x_1869_; uint8_t v_tag_1870_; 
v___x_1869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1856_);
lean_ctor_set(v___x_1869_, 1, v___y_1867_);
v_tag_1870_ = 0;
struct lean_results_1 _res = {v___x_1869_, v_tag_1870_};
return _res;
}
else
{
lean_dec_ref(v___x_1856_);
struct lean_results_1 _res = {v___y_1867_, v___y_1868_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1875_; 
lean_del_object(v___x_1838_);
lean_dec_ref(v_code_1836_);
lean_dec_ref(v_params_1835_);
lean_del_object(v___x_1824_);
lean_dec(v_discr_1821_);
v_tag_1875_ = 1;
struct lean_results_1 _res = {v___y_1842_, v_tag_1875_};
return _res;
}
}
}
else
{
lean_object* v___x_1878_; 
lean_dec(v___x_1834_);
lean_del_object(v___x_1824_);
lean_dec(v_discr_1821_);
v___x_1878_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__5, &l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__5_once, _init_l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___closed__5);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1878_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_);
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__1(void){
_start:
{
lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1885_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_1886_ = lean_unsigned_to_nat(2u);
v___x_1887_ = lean_unsigned_to_nat(249u);
v___x_1888_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__0));
v___x_1889_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1890_ = l_mkPanicMessageWithDecl(v___x_1889_, v___x_1888_, v___x_1887_, v___x_1886_, v___x_1885_);
return v___x_1890_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__4(void){
_start:
{
lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; 
v___x_1894_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_1895_ = lean_unsigned_to_nat(34u);
v___x_1896_ = lean_unsigned_to_nat(250u);
v___x_1897_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__0));
v___x_1898_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1899_ = l_mkPanicMessageWithDecl(v___x_1898_, v___x_1897_, v___x_1896_, v___x_1895_, v___x_1894_);
return v___x_1899_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloatToMono___redArg(lean_object* v_c_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_){
_start:
{
lean_object* v_discr_1907_; lean_object* v_alts_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1967_; 
v_discr_1907_ = lean_ctor_get(v_c_1900_, 2);
v_alts_1908_ = lean_ctor_get(v_c_1900_, 3);
v_isSharedCheck_1967_ = !lean_is_exclusive(v_c_1900_);
if (v_isSharedCheck_1967_ == 0)
{
lean_object* v_unused_1968_; lean_object* v_unused_1969_; 
v_unused_1968_ = lean_ctor_get(v_c_1900_, 1);
lean_dec(v_unused_1968_);
v_unused_1969_ = lean_ctor_get(v_c_1900_, 0);
lean_dec(v_unused_1969_);
v___x_1910_ = v_c_1900_;
v_isShared_1911_ = v_isSharedCheck_1967_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_alts_1908_);
lean_inc(v_discr_1907_);
lean_dec(v_c_1900_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1967_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___x_1912_; lean_object* v___x_1913_; uint8_t v___x_1914_; 
v___x_1912_ = lean_array_get_size(v_alts_1908_);
v___x_1913_ = lean_unsigned_to_nat(1u);
v___x_1914_ = lean_nat_dec_eq(v___x_1912_, v___x_1913_);
if (v___x_1914_ == 0)
{
lean_object* v___x_1915_; 
lean_del_object(v___x_1910_);
lean_dec_ref(v_alts_1908_);
lean_dec(v_discr_1907_);
v___x_1915_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1915_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_);
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1918_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_1919_ = lean_unsigned_to_nat(0u);
v___x_1920_ = lean_array_get(v___x_1918_, v_alts_1908_, v___x_1919_);
lean_dec_ref(v_alts_1908_);
if (lean_obj_tag(v___x_1920_) == 0)
{
lean_object* v_params_1921_; lean_object* v_code_1922_; lean_object* v___x_1924_; uint8_t v_isShared_1925_; uint8_t v_isSharedCheck_1962_; 
v_params_1921_ = lean_ctor_get(v___x_1920_, 1);
v_code_1922_ = lean_ctor_get(v___x_1920_, 2);
v_isSharedCheck_1962_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1962_ == 0)
{
lean_object* v_unused_1963_; 
v_unused_1963_ = lean_ctor_get(v___x_1920_, 0);
lean_dec(v_unused_1963_);
v___x_1924_ = v___x_1920_;
v_isShared_1925_ = v_isSharedCheck_1962_;
goto v_resetjp_1923_;
}
else
{
lean_inc(v_code_1922_);
lean_inc(v_params_1921_);
lean_dec(v___x_1920_);
v___x_1924_ = lean_box(0);
v_isShared_1925_ = v_isSharedCheck_1962_;
goto v_resetjp_1923_;
}
v_resetjp_1923_:
{
uint8_t v___x_1926_; lean_object* v___x_1927_; lean_object* v___y_1928_; uint8_t v___y_1929_; 
v___x_1926_ = 0;
v___x_1927_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_1926_, v_params_1921_, v_a_1903_);
v___y_1928_ = _res.v0;
v___y_1929_ = _res.v1;
}
if (v___y_1929_ == 0)
{
lean_object* v___x_1930_; lean_object* v_fvarId_1931_; lean_object* v_binderName_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1940_; 
lean_dec(v___y_1928_);
v___x_1930_ = lean_array_get(v___x_1927_, v_params_1921_, v___x_1919_);
lean_dec_ref(v_params_1921_);
v_fvarId_1931_ = lean_ctor_get(v___x_1930_, 0);
lean_inc(v_fvarId_1931_);
v_binderName_1932_ = lean_ctor_get(v___x_1930_, 1);
lean_inc(v_binderName_1932_);
lean_dec(v___x_1930_);
v___x_1933_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_1934_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__3));
v___x_1935_ = lean_box(0);
v___x_1936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1936_, 0, v_discr_1907_);
v___x_1937_ = lean_mk_empty_array_with_capacity(v___x_1913_);
v___x_1938_ = lean_array_push(v___x_1937_, v___x_1936_);
if (v_isShared_1925_ == 0)
{
lean_ctor_set_tag(v___x_1924_, 3);
lean_ctor_set(v___x_1924_, 2, v___x_1938_);
lean_ctor_set(v___x_1924_, 1, v___x_1935_);
lean_ctor_set(v___x_1924_, 0, v___x_1934_);
v___x_1940_ = v___x_1924_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1960_; 
v_reuseFailAlloc_1960_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1960_, 0, v___x_1934_);
lean_ctor_set(v_reuseFailAlloc_1960_, 1, v___x_1935_);
lean_ctor_set(v_reuseFailAlloc_1960_, 2, v___x_1938_);
v___x_1940_ = v_reuseFailAlloc_1960_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
lean_object* v___x_1942_; 
if (v_isShared_1911_ == 0)
{
lean_ctor_set(v___x_1910_, 3, v___x_1940_);
lean_ctor_set(v___x_1910_, 2, v___x_1933_);
lean_ctor_set(v___x_1910_, 1, v_binderName_1932_);
lean_ctor_set(v___x_1910_, 0, v_fvarId_1931_);
v___x_1942_ = v___x_1910_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_fvarId_1931_);
lean_ctor_set(v_reuseFailAlloc_1959_, 1, v_binderName_1932_);
lean_ctor_set(v_reuseFailAlloc_1959_, 2, v___x_1933_);
lean_ctor_set(v_reuseFailAlloc_1959_, 3, v___x_1940_);
v___x_1942_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
lean_object* v___x_1943_; lean_object* v_lctx_1944_; lean_object* v_nextIdx_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1958_; 
v___x_1943_ = lean_st_ref_take(v_a_1903_);
v_lctx_1944_ = lean_ctor_get(v___x_1943_, 0);
v_nextIdx_1945_ = lean_ctor_get(v___x_1943_, 1);
v_isSharedCheck_1958_ = !lean_is_exclusive(v___x_1943_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1947_ = v___x_1943_;
v_isShared_1948_ = v_isSharedCheck_1958_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_nextIdx_1945_);
lean_inc(v_lctx_1944_);
lean_dec(v___x_1943_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1958_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v___x_1949_; lean_object* v___x_1951_; 
lean_inc_ref(v___x_1942_);
v___x_1949_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_1926_, v_lctx_1944_, v___x_1942_);
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 0, v___x_1949_);
v___x_1951_ = v___x_1947_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v___x_1949_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v_nextIdx_1945_);
v___x_1951_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
lean_object* v___x_1952_; lean_object* v___y_1953_; uint8_t v___y_1954_; 
v___x_1952_ = lean_st_ref_put(v_a_1903_, v___x_1951_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_1922_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_);
v___y_1953_ = _res.v0;
v___y_1954_ = _res.v1;
}
if (v___y_1954_ == 0)
{
lean_object* v___x_1955_; uint8_t v_tag_1956_; 
v___x_1955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1942_);
lean_ctor_set(v___x_1955_, 1, v___y_1953_);
v_tag_1956_ = 0;
struct lean_results_1 _res = {v___x_1955_, v_tag_1956_};
return _res;
}
else
{
lean_dec_ref(v___x_1942_);
struct lean_results_1 _res = {v___y_1953_, v___y_1954_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1961_; 
lean_del_object(v___x_1924_);
lean_dec_ref(v_code_1922_);
lean_dec_ref(v_params_1921_);
lean_del_object(v___x_1910_);
lean_dec(v_discr_1907_);
v_tag_1961_ = 1;
struct lean_results_1 _res = {v___y_1928_, v_tag_1961_};
return _res;
}
}
}
else
{
lean_object* v___x_1964_; 
lean_dec(v___x_1920_);
lean_del_object(v___x_1910_);
lean_dec(v_discr_1907_);
v___x_1964_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__4, &l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_casesFloatToMono___redArg___closed__4);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_1964_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_);
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__1(void){
_start:
{
lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; 
v___x_1971_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_1972_ = lean_unsigned_to_nat(2u);
v___x_1973_ = lean_unsigned_to_nat(238u);
v___x_1974_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__0));
v___x_1975_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1976_ = l_mkPanicMessageWithDecl(v___x_1975_, v___x_1974_, v___x_1973_, v___x_1972_, v___x_1971_);
return v___x_1976_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__5(void){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v___x_1981_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_1982_ = lean_unsigned_to_nat(34u);
v___x_1983_ = lean_unsigned_to_nat(239u);
v___x_1984_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__0));
v___x_1985_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_1986_ = l_mkPanicMessageWithDecl(v___x_1985_, v___x_1984_, v___x_1983_, v___x_1982_, v___x_1981_);
return v___x_1986_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesStringToMono___redArg(lean_object* v_c_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_){
_start:
{
lean_object* v_discr_1994_; lean_object* v_alts_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2054_; 
v_discr_1994_ = lean_ctor_get(v_c_1987_, 2);
v_alts_1995_ = lean_ctor_get(v_c_1987_, 3);
v_isSharedCheck_2054_ = !lean_is_exclusive(v_c_1987_);
if (v_isSharedCheck_2054_ == 0)
{
lean_object* v_unused_2055_; lean_object* v_unused_2056_; 
v_unused_2055_ = lean_ctor_get(v_c_1987_, 1);
lean_dec(v_unused_2055_);
v_unused_2056_ = lean_ctor_get(v_c_1987_, 0);
lean_dec(v_unused_2056_);
v___x_1997_ = v_c_1987_;
v_isShared_1998_ = v_isSharedCheck_2054_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_alts_1995_);
lean_inc(v_discr_1994_);
lean_dec(v_c_1987_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2054_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; uint8_t v___x_2001_; 
v___x_1999_ = lean_array_get_size(v_alts_1995_);
v___x_2000_ = lean_unsigned_to_nat(1u);
v___x_2001_ = lean_nat_dec_eq(v___x_1999_, v___x_2000_);
if (v___x_2001_ == 0)
{
lean_object* v___x_2002_; 
lean_del_object(v___x_1997_);
lean_dec_ref(v_alts_1995_);
lean_dec(v_discr_1994_);
v___x_2002_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2002_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_);
}
else
{
lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; 
v___x_2005_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_2006_ = lean_unsigned_to_nat(0u);
v___x_2007_ = lean_array_get(v___x_2005_, v_alts_1995_, v___x_2006_);
lean_dec_ref(v_alts_1995_);
if (lean_obj_tag(v___x_2007_) == 0)
{
lean_object* v_params_2008_; lean_object* v_code_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2049_; 
v_params_2008_ = lean_ctor_get(v___x_2007_, 1);
v_code_2009_ = lean_ctor_get(v___x_2007_, 2);
v_isSharedCheck_2049_ = !lean_is_exclusive(v___x_2007_);
if (v_isSharedCheck_2049_ == 0)
{
lean_object* v_unused_2050_; 
v_unused_2050_ = lean_ctor_get(v___x_2007_, 0);
lean_dec(v_unused_2050_);
v___x_2011_ = v___x_2007_;
v_isShared_2012_ = v_isSharedCheck_2049_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_code_2009_);
lean_inc(v_params_2008_);
lean_dec(v___x_2007_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2049_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
uint8_t v___x_2013_; lean_object* v___x_2014_; lean_object* v___y_2015_; uint8_t v___y_2016_; 
v___x_2013_ = 0;
v___x_2014_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_2013_, v_params_2008_, v_a_1990_);
v___y_2015_ = _res.v0;
v___y_2016_ = _res.v1;
}
if (v___y_2016_ == 0)
{
lean_object* v___x_2017_; lean_object* v_fvarId_2018_; lean_object* v_binderName_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2027_; 
lean_dec(v___y_2015_);
v___x_2017_ = lean_array_get(v___x_2014_, v_params_2008_, v___x_2006_);
lean_dec_ref(v_params_2008_);
v_fvarId_2018_ = lean_ctor_get(v___x_2017_, 0);
lean_inc(v_fvarId_2018_);
v_binderName_2019_ = lean_ctor_get(v___x_2017_, 1);
lean_inc(v_binderName_2019_);
lean_dec(v___x_2017_);
v___x_2020_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_2021_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__4));
v___x_2022_ = lean_box(0);
v___x_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2023_, 0, v_discr_1994_);
v___x_2024_ = lean_mk_empty_array_with_capacity(v___x_2000_);
v___x_2025_ = lean_array_push(v___x_2024_, v___x_2023_);
if (v_isShared_2012_ == 0)
{
lean_ctor_set_tag(v___x_2011_, 3);
lean_ctor_set(v___x_2011_, 2, v___x_2025_);
lean_ctor_set(v___x_2011_, 1, v___x_2022_);
lean_ctor_set(v___x_2011_, 0, v___x_2021_);
v___x_2027_ = v___x_2011_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v___x_2021_);
lean_ctor_set(v_reuseFailAlloc_2047_, 1, v___x_2022_);
lean_ctor_set(v_reuseFailAlloc_2047_, 2, v___x_2025_);
v___x_2027_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
lean_object* v___x_2029_; 
if (v_isShared_1998_ == 0)
{
lean_ctor_set(v___x_1997_, 3, v___x_2027_);
lean_ctor_set(v___x_1997_, 2, v___x_2020_);
lean_ctor_set(v___x_1997_, 1, v_binderName_2019_);
lean_ctor_set(v___x_1997_, 0, v_fvarId_2018_);
v___x_2029_ = v___x_1997_;
goto v_reusejp_2028_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_fvarId_2018_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v_binderName_2019_);
lean_ctor_set(v_reuseFailAlloc_2046_, 2, v___x_2020_);
lean_ctor_set(v_reuseFailAlloc_2046_, 3, v___x_2027_);
v___x_2029_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2028_;
}
v_reusejp_2028_:
{
lean_object* v___x_2030_; lean_object* v_lctx_2031_; lean_object* v_nextIdx_2032_; lean_object* v___x_2034_; uint8_t v_isShared_2035_; uint8_t v_isSharedCheck_2045_; 
v___x_2030_ = lean_st_ref_take(v_a_1990_);
v_lctx_2031_ = lean_ctor_get(v___x_2030_, 0);
v_nextIdx_2032_ = lean_ctor_get(v___x_2030_, 1);
v_isSharedCheck_2045_ = !lean_is_exclusive(v___x_2030_);
if (v_isSharedCheck_2045_ == 0)
{
v___x_2034_ = v___x_2030_;
v_isShared_2035_ = v_isSharedCheck_2045_;
goto v_resetjp_2033_;
}
else
{
lean_inc(v_nextIdx_2032_);
lean_inc(v_lctx_2031_);
lean_dec(v___x_2030_);
v___x_2034_ = lean_box(0);
v_isShared_2035_ = v_isSharedCheck_2045_;
goto v_resetjp_2033_;
}
v_resetjp_2033_:
{
lean_object* v___x_2036_; lean_object* v___x_2038_; 
lean_inc_ref(v___x_2029_);
v___x_2036_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2013_, v_lctx_2031_, v___x_2029_);
if (v_isShared_2035_ == 0)
{
lean_ctor_set(v___x_2034_, 0, v___x_2036_);
v___x_2038_ = v___x_2034_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v___x_2036_);
lean_ctor_set(v_reuseFailAlloc_2044_, 1, v_nextIdx_2032_);
v___x_2038_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
lean_object* v___x_2039_; lean_object* v___y_2040_; uint8_t v___y_2041_; 
v___x_2039_ = lean_st_ref_put(v_a_1990_, v___x_2038_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2009_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_);
v___y_2040_ = _res.v0;
v___y_2041_ = _res.v1;
}
if (v___y_2041_ == 0)
{
lean_object* v___x_2042_; uint8_t v_tag_2043_; 
v___x_2042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2042_, 0, v___x_2029_);
lean_ctor_set(v___x_2042_, 1, v___y_2040_);
v_tag_2043_ = 0;
struct lean_results_1 _res = {v___x_2042_, v_tag_2043_};
return _res;
}
else
{
lean_dec_ref(v___x_2029_);
struct lean_results_1 _res = {v___y_2040_, v___y_2041_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2048_; 
lean_del_object(v___x_2011_);
lean_dec_ref(v_code_2009_);
lean_dec_ref(v_params_2008_);
lean_del_object(v___x_1997_);
lean_dec(v_discr_1994_);
v_tag_2048_ = 1;
struct lean_results_1 _res = {v___y_2015_, v_tag_2048_};
return _res;
}
}
}
else
{
lean_object* v___x_2051_; 
lean_dec(v___x_2007_);
lean_del_object(v___x_1997_);
lean_dec(v_discr_1994_);
v___x_2051_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__5, &l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__5_once, _init_l_Lean_Compiler_LCNF_casesStringToMono___redArg___closed__5);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2051_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_);
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__1(void){
_start:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2058_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_2059_ = lean_unsigned_to_nat(2u);
v___x_2060_ = lean_unsigned_to_nat(227u);
v___x_2061_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__0));
v___x_2062_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_2063_ = l_mkPanicMessageWithDecl(v___x_2062_, v___x_2061_, v___x_2060_, v___x_2059_, v___x_2058_);
return v___x_2063_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__4(void){
_start:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; 
v___x_2068_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_2069_ = lean_unsigned_to_nat(34u);
v___x_2070_ = lean_unsigned_to_nat(228u);
v___x_2071_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__0));
v___x_2072_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_2073_ = l_mkPanicMessageWithDecl(v___x_2072_, v___x_2071_, v___x_2070_, v___x_2069_, v___x_2068_);
return v___x_2073_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg(lean_object* v_c_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_){
_start:
{
lean_object* v_discr_2081_; lean_object* v_alts_2082_; lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2141_; 
v_discr_2081_ = lean_ctor_get(v_c_2074_, 2);
v_alts_2082_ = lean_ctor_get(v_c_2074_, 3);
v_isSharedCheck_2141_ = !lean_is_exclusive(v_c_2074_);
if (v_isSharedCheck_2141_ == 0)
{
lean_object* v_unused_2142_; lean_object* v_unused_2143_; 
v_unused_2142_ = lean_ctor_get(v_c_2074_, 1);
lean_dec(v_unused_2142_);
v_unused_2143_ = lean_ctor_get(v_c_2074_, 0);
lean_dec(v_unused_2143_);
v___x_2084_ = v_c_2074_;
v_isShared_2085_ = v_isSharedCheck_2141_;
goto v_resetjp_2083_;
}
else
{
lean_inc(v_alts_2082_);
lean_inc(v_discr_2081_);
lean_dec(v_c_2074_);
v___x_2084_ = lean_box(0);
v_isShared_2085_ = v_isSharedCheck_2141_;
goto v_resetjp_2083_;
}
v_resetjp_2083_:
{
lean_object* v___x_2086_; lean_object* v___x_2087_; uint8_t v___x_2088_; 
v___x_2086_ = lean_array_get_size(v_alts_2082_);
v___x_2087_ = lean_unsigned_to_nat(1u);
v___x_2088_ = lean_nat_dec_eq(v___x_2086_, v___x_2087_);
if (v___x_2088_ == 0)
{
lean_object* v___x_2089_; 
lean_del_object(v___x_2084_);
lean_dec_ref(v_alts_2082_);
lean_dec(v_discr_2081_);
v___x_2089_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2089_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_);
}
else
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v___x_2092_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_2093_ = lean_unsigned_to_nat(0u);
v___x_2094_ = lean_array_get(v___x_2092_, v_alts_2082_, v___x_2093_);
lean_dec_ref(v_alts_2082_);
if (lean_obj_tag(v___x_2094_) == 0)
{
lean_object* v_params_2095_; lean_object* v_code_2096_; lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2136_; 
v_params_2095_ = lean_ctor_get(v___x_2094_, 1);
v_code_2096_ = lean_ctor_get(v___x_2094_, 2);
v_isSharedCheck_2136_ = !lean_is_exclusive(v___x_2094_);
if (v_isSharedCheck_2136_ == 0)
{
lean_object* v_unused_2137_; 
v_unused_2137_ = lean_ctor_get(v___x_2094_, 0);
lean_dec(v_unused_2137_);
v___x_2098_ = v___x_2094_;
v_isShared_2099_ = v_isSharedCheck_2136_;
goto v_resetjp_2097_;
}
else
{
lean_inc(v_code_2096_);
lean_inc(v_params_2095_);
lean_dec(v___x_2094_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2136_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
uint8_t v___x_2100_; lean_object* v___x_2101_; lean_object* v___y_2102_; uint8_t v___y_2103_; 
v___x_2100_ = 0;
v___x_2101_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_2100_, v_params_2095_, v_a_2077_);
v___y_2102_ = _res.v0;
v___y_2103_ = _res.v1;
}
if (v___y_2103_ == 0)
{
lean_object* v___x_2104_; lean_object* v_fvarId_2105_; lean_object* v_binderName_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2114_; 
lean_dec(v___y_2102_);
v___x_2104_ = lean_array_get(v___x_2101_, v_params_2095_, v___x_2093_);
lean_dec_ref(v_params_2095_);
v_fvarId_2105_ = lean_ctor_get(v___x_2104_, 0);
lean_inc(v_fvarId_2105_);
v_binderName_2106_ = lean_ctor_get(v___x_2104_, 1);
lean_inc(v_binderName_2106_);
lean_dec(v___x_2104_);
v___x_2107_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_2108_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__3));
v___x_2109_ = lean_box(0);
v___x_2110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2110_, 0, v_discr_2081_);
v___x_2111_ = lean_mk_empty_array_with_capacity(v___x_2087_);
v___x_2112_ = lean_array_push(v___x_2111_, v___x_2110_);
if (v_isShared_2099_ == 0)
{
lean_ctor_set_tag(v___x_2098_, 3);
lean_ctor_set(v___x_2098_, 2, v___x_2112_);
lean_ctor_set(v___x_2098_, 1, v___x_2109_);
lean_ctor_set(v___x_2098_, 0, v___x_2108_);
v___x_2114_ = v___x_2098_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2134_; 
v_reuseFailAlloc_2134_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2134_, 0, v___x_2108_);
lean_ctor_set(v_reuseFailAlloc_2134_, 1, v___x_2109_);
lean_ctor_set(v_reuseFailAlloc_2134_, 2, v___x_2112_);
v___x_2114_ = v_reuseFailAlloc_2134_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
lean_object* v___x_2116_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 3, v___x_2114_);
lean_ctor_set(v___x_2084_, 2, v___x_2107_);
lean_ctor_set(v___x_2084_, 1, v_binderName_2106_);
lean_ctor_set(v___x_2084_, 0, v_fvarId_2105_);
v___x_2116_ = v___x_2084_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v_fvarId_2105_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v_binderName_2106_);
lean_ctor_set(v_reuseFailAlloc_2133_, 2, v___x_2107_);
lean_ctor_set(v_reuseFailAlloc_2133_, 3, v___x_2114_);
v___x_2116_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
lean_object* v___x_2117_; lean_object* v_lctx_2118_; lean_object* v_nextIdx_2119_; lean_object* v___x_2121_; uint8_t v_isShared_2122_; uint8_t v_isSharedCheck_2132_; 
v___x_2117_ = lean_st_ref_take(v_a_2077_);
v_lctx_2118_ = lean_ctor_get(v___x_2117_, 0);
v_nextIdx_2119_ = lean_ctor_get(v___x_2117_, 1);
v_isSharedCheck_2132_ = !lean_is_exclusive(v___x_2117_);
if (v_isSharedCheck_2132_ == 0)
{
v___x_2121_ = v___x_2117_;
v_isShared_2122_ = v_isSharedCheck_2132_;
goto v_resetjp_2120_;
}
else
{
lean_inc(v_nextIdx_2119_);
lean_inc(v_lctx_2118_);
lean_dec(v___x_2117_);
v___x_2121_ = lean_box(0);
v_isShared_2122_ = v_isSharedCheck_2132_;
goto v_resetjp_2120_;
}
v_resetjp_2120_:
{
lean_object* v___x_2123_; lean_object* v___x_2125_; 
lean_inc_ref(v___x_2116_);
v___x_2123_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2100_, v_lctx_2118_, v___x_2116_);
if (v_isShared_2122_ == 0)
{
lean_ctor_set(v___x_2121_, 0, v___x_2123_);
v___x_2125_ = v___x_2121_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2131_; 
v_reuseFailAlloc_2131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2131_, 0, v___x_2123_);
lean_ctor_set(v_reuseFailAlloc_2131_, 1, v_nextIdx_2119_);
v___x_2125_ = v_reuseFailAlloc_2131_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
lean_object* v___x_2126_; lean_object* v___y_2127_; uint8_t v___y_2128_; 
v___x_2126_ = lean_st_ref_put(v_a_2077_, v___x_2125_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2096_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_);
v___y_2127_ = _res.v0;
v___y_2128_ = _res.v1;
}
if (v___y_2128_ == 0)
{
lean_object* v___x_2129_; uint8_t v_tag_2130_; 
v___x_2129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2116_);
lean_ctor_set(v___x_2129_, 1, v___y_2127_);
v_tag_2130_ = 0;
struct lean_results_1 _res = {v___x_2129_, v_tag_2130_};
return _res;
}
else
{
lean_dec_ref(v___x_2116_);
struct lean_results_1 _res = {v___y_2127_, v___y_2128_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2135_; 
lean_del_object(v___x_2098_);
lean_dec_ref(v_code_2096_);
lean_dec_ref(v_params_2095_);
lean_del_object(v___x_2084_);
lean_dec(v_discr_2081_);
v_tag_2135_ = 1;
struct lean_results_1 _res = {v___y_2102_, v_tag_2135_};
return _res;
}
}
}
else
{
lean_object* v___x_2138_; 
lean_dec(v___x_2094_);
lean_del_object(v___x_2084_);
lean_dec(v_discr_2081_);
v___x_2138_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__4, &l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___closed__4);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2138_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_);
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__1(void){
_start:
{
lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; 
v___x_2145_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_2146_ = lean_unsigned_to_nat(2u);
v___x_2147_ = lean_unsigned_to_nat(215u);
v___x_2148_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__0));
v___x_2149_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_2150_ = l_mkPanicMessageWithDecl(v___x_2149_, v___x_2148_, v___x_2147_, v___x_2146_, v___x_2145_);
return v___x_2150_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__5(void){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; 
v___x_2154_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_2155_ = lean_unsigned_to_nat(34u);
v___x_2156_ = lean_unsigned_to_nat(216u);
v___x_2157_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__0));
v___x_2158_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_2159_ = l_mkPanicMessageWithDecl(v___x_2158_, v___x_2157_, v___x_2156_, v___x_2155_, v___x_2154_);
return v___x_2159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg(lean_object* v_c_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_){
_start:
{
lean_object* v_discr_2167_; lean_object* v_alts_2168_; lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2227_; 
v_discr_2167_ = lean_ctor_get(v_c_2160_, 2);
v_alts_2168_ = lean_ctor_get(v_c_2160_, 3);
v_isSharedCheck_2227_ = !lean_is_exclusive(v_c_2160_);
if (v_isSharedCheck_2227_ == 0)
{
lean_object* v_unused_2228_; lean_object* v_unused_2229_; 
v_unused_2228_ = lean_ctor_get(v_c_2160_, 1);
lean_dec(v_unused_2228_);
v_unused_2229_ = lean_ctor_get(v_c_2160_, 0);
lean_dec(v_unused_2229_);
v___x_2170_ = v_c_2160_;
v_isShared_2171_ = v_isSharedCheck_2227_;
goto v_resetjp_2169_;
}
else
{
lean_inc(v_alts_2168_);
lean_inc(v_discr_2167_);
lean_dec(v_c_2160_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2227_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; uint8_t v___x_2174_; 
v___x_2172_ = lean_array_get_size(v_alts_2168_);
v___x_2173_ = lean_unsigned_to_nat(1u);
v___x_2174_ = lean_nat_dec_eq(v___x_2172_, v___x_2173_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2175_; 
lean_del_object(v___x_2170_);
lean_dec_ref(v_alts_2168_);
lean_dec(v_discr_2167_);
v___x_2175_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2175_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
}
else
{
lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2178_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_2179_ = lean_unsigned_to_nat(0u);
v___x_2180_ = lean_array_get(v___x_2178_, v_alts_2168_, v___x_2179_);
lean_dec_ref(v_alts_2168_);
if (lean_obj_tag(v___x_2180_) == 0)
{
lean_object* v_params_2181_; lean_object* v_code_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2222_; 
v_params_2181_ = lean_ctor_get(v___x_2180_, 1);
v_code_2182_ = lean_ctor_get(v___x_2180_, 2);
v_isSharedCheck_2222_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2222_ == 0)
{
lean_object* v_unused_2223_; 
v_unused_2223_ = lean_ctor_get(v___x_2180_, 0);
lean_dec(v_unused_2223_);
v___x_2184_ = v___x_2180_;
v_isShared_2185_ = v_isSharedCheck_2222_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_code_2182_);
lean_inc(v_params_2181_);
lean_dec(v___x_2180_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2222_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
uint8_t v___x_2186_; lean_object* v___x_2187_; lean_object* v___y_2188_; uint8_t v___y_2189_; 
v___x_2186_ = 0;
v___x_2187_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_2186_, v_params_2181_, v_a_2163_);
v___y_2188_ = _res.v0;
v___y_2189_ = _res.v1;
}
if (v___y_2189_ == 0)
{
lean_object* v___x_2190_; lean_object* v_fvarId_2191_; lean_object* v_binderName_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2200_; 
lean_dec(v___y_2188_);
v___x_2190_ = lean_array_get(v___x_2187_, v_params_2181_, v___x_2179_);
lean_dec_ref(v_params_2181_);
v_fvarId_2191_ = lean_ctor_get(v___x_2190_, 0);
lean_inc(v_fvarId_2191_);
v_binderName_2192_ = lean_ctor_get(v___x_2190_, 1);
lean_inc(v_binderName_2192_);
lean_dec(v___x_2190_);
v___x_2193_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_2194_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__4));
v___x_2195_ = lean_box(0);
v___x_2196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2196_, 0, v_discr_2167_);
v___x_2197_ = lean_mk_empty_array_with_capacity(v___x_2173_);
v___x_2198_ = lean_array_push(v___x_2197_, v___x_2196_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set_tag(v___x_2184_, 3);
lean_ctor_set(v___x_2184_, 2, v___x_2198_);
lean_ctor_set(v___x_2184_, 1, v___x_2195_);
lean_ctor_set(v___x_2184_, 0, v___x_2194_);
v___x_2200_ = v___x_2184_;
goto v_reusejp_2199_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v___x_2194_);
lean_ctor_set(v_reuseFailAlloc_2220_, 1, v___x_2195_);
lean_ctor_set(v_reuseFailAlloc_2220_, 2, v___x_2198_);
v___x_2200_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2199_;
}
v_reusejp_2199_:
{
lean_object* v___x_2202_; 
if (v_isShared_2171_ == 0)
{
lean_ctor_set(v___x_2170_, 3, v___x_2200_);
lean_ctor_set(v___x_2170_, 2, v___x_2193_);
lean_ctor_set(v___x_2170_, 1, v_binderName_2192_);
lean_ctor_set(v___x_2170_, 0, v_fvarId_2191_);
v___x_2202_ = v___x_2170_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2219_; 
v_reuseFailAlloc_2219_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2219_, 0, v_fvarId_2191_);
lean_ctor_set(v_reuseFailAlloc_2219_, 1, v_binderName_2192_);
lean_ctor_set(v_reuseFailAlloc_2219_, 2, v___x_2193_);
lean_ctor_set(v_reuseFailAlloc_2219_, 3, v___x_2200_);
v___x_2202_ = v_reuseFailAlloc_2219_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
lean_object* v___x_2203_; lean_object* v_lctx_2204_; lean_object* v_nextIdx_2205_; lean_object* v___x_2207_; uint8_t v_isShared_2208_; uint8_t v_isSharedCheck_2218_; 
v___x_2203_ = lean_st_ref_take(v_a_2163_);
v_lctx_2204_ = lean_ctor_get(v___x_2203_, 0);
v_nextIdx_2205_ = lean_ctor_get(v___x_2203_, 1);
v_isSharedCheck_2218_ = !lean_is_exclusive(v___x_2203_);
if (v_isSharedCheck_2218_ == 0)
{
v___x_2207_ = v___x_2203_;
v_isShared_2208_ = v_isSharedCheck_2218_;
goto v_resetjp_2206_;
}
else
{
lean_inc(v_nextIdx_2205_);
lean_inc(v_lctx_2204_);
lean_dec(v___x_2203_);
v___x_2207_ = lean_box(0);
v_isShared_2208_ = v_isSharedCheck_2218_;
goto v_resetjp_2206_;
}
v_resetjp_2206_:
{
lean_object* v___x_2209_; lean_object* v___x_2211_; 
lean_inc_ref(v___x_2202_);
v___x_2209_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2186_, v_lctx_2204_, v___x_2202_);
if (v_isShared_2208_ == 0)
{
lean_ctor_set(v___x_2207_, 0, v___x_2209_);
v___x_2211_ = v___x_2207_;
goto v_reusejp_2210_;
}
else
{
lean_object* v_reuseFailAlloc_2217_; 
v_reuseFailAlloc_2217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2217_, 0, v___x_2209_);
lean_ctor_set(v_reuseFailAlloc_2217_, 1, v_nextIdx_2205_);
v___x_2211_ = v_reuseFailAlloc_2217_;
goto v_reusejp_2210_;
}
v_reusejp_2210_:
{
lean_object* v___x_2212_; lean_object* v___y_2213_; uint8_t v___y_2214_; 
v___x_2212_ = lean_st_ref_put(v_a_2163_, v___x_2211_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2182_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
v___y_2213_ = _res.v0;
v___y_2214_ = _res.v1;
}
if (v___y_2214_ == 0)
{
lean_object* v___x_2215_; uint8_t v_tag_2216_; 
v___x_2215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2202_);
lean_ctor_set(v___x_2215_, 1, v___y_2213_);
v_tag_2216_ = 0;
struct lean_results_1 _res = {v___x_2215_, v_tag_2216_};
return _res;
}
else
{
lean_dec_ref(v___x_2202_);
struct lean_results_1 _res = {v___y_2213_, v___y_2214_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2221_; 
lean_del_object(v___x_2184_);
lean_dec_ref(v_code_2182_);
lean_dec_ref(v_params_2181_);
lean_del_object(v___x_2170_);
lean_dec(v_discr_2167_);
v_tag_2221_ = 1;
struct lean_results_1 _res = {v___y_2188_, v_tag_2221_};
return _res;
}
}
}
else
{
lean_object* v___x_2224_; 
lean_dec(v___x_2180_);
lean_del_object(v___x_2170_);
lean_dec(v_discr_2167_);
v___x_2224_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__5, &l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__5_once, _init_l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___closed__5);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2224_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__1(void){
_start:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2231_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_2232_ = lean_unsigned_to_nat(2u);
v___x_2233_ = lean_unsigned_to_nat(203u);
v___x_2234_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__0));
v___x_2235_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_2236_ = l_mkPanicMessageWithDecl(v___x_2235_, v___x_2234_, v___x_2233_, v___x_2232_, v___x_2231_);
return v___x_2236_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__6(void){
_start:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2241_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_2242_ = lean_unsigned_to_nat(34u);
v___x_2243_ = lean_unsigned_to_nat(204u);
v___x_2244_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__0));
v___x_2245_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_2246_ = l_mkPanicMessageWithDecl(v___x_2245_, v___x_2244_, v___x_2243_, v___x_2242_, v___x_2241_);
return v___x_2246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesArrayToMono___redArg(lean_object* v_c_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_){
_start:
{
lean_object* v_discr_2254_; lean_object* v_alts_2255_; lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2314_; 
v_discr_2254_ = lean_ctor_get(v_c_2247_, 2);
v_alts_2255_ = lean_ctor_get(v_c_2247_, 3);
v_isSharedCheck_2314_ = !lean_is_exclusive(v_c_2247_);
if (v_isSharedCheck_2314_ == 0)
{
lean_object* v_unused_2315_; lean_object* v_unused_2316_; 
v_unused_2315_ = lean_ctor_get(v_c_2247_, 1);
lean_dec(v_unused_2315_);
v_unused_2316_ = lean_ctor_get(v_c_2247_, 0);
lean_dec(v_unused_2316_);
v___x_2257_ = v_c_2247_;
v_isShared_2258_ = v_isSharedCheck_2314_;
goto v_resetjp_2256_;
}
else
{
lean_inc(v_alts_2255_);
lean_inc(v_discr_2254_);
lean_dec(v_c_2247_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2314_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
lean_object* v___x_2259_; lean_object* v___x_2260_; uint8_t v___x_2261_; 
v___x_2259_ = lean_array_get_size(v_alts_2255_);
v___x_2260_ = lean_unsigned_to_nat(1u);
v___x_2261_ = lean_nat_dec_eq(v___x_2259_, v___x_2260_);
if (v___x_2261_ == 0)
{
lean_object* v___x_2262_; 
lean_del_object(v___x_2257_);
lean_dec_ref(v_alts_2255_);
lean_dec(v_discr_2254_);
v___x_2262_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2262_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_);
}
else
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; 
v___x_2265_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_2266_ = lean_unsigned_to_nat(0u);
v___x_2267_ = lean_array_get(v___x_2265_, v_alts_2255_, v___x_2266_);
lean_dec_ref(v_alts_2255_);
if (lean_obj_tag(v___x_2267_) == 0)
{
lean_object* v_params_2268_; lean_object* v_code_2269_; lean_object* v___x_2271_; uint8_t v_isShared_2272_; uint8_t v_isSharedCheck_2309_; 
v_params_2268_ = lean_ctor_get(v___x_2267_, 1);
v_code_2269_ = lean_ctor_get(v___x_2267_, 2);
v_isSharedCheck_2309_ = !lean_is_exclusive(v___x_2267_);
if (v_isSharedCheck_2309_ == 0)
{
lean_object* v_unused_2310_; 
v_unused_2310_ = lean_ctor_get(v___x_2267_, 0);
lean_dec(v_unused_2310_);
v___x_2271_ = v___x_2267_;
v_isShared_2272_ = v_isSharedCheck_2309_;
goto v_resetjp_2270_;
}
else
{
lean_inc(v_code_2269_);
lean_inc(v_params_2268_);
lean_dec(v___x_2267_);
v___x_2271_ = lean_box(0);
v_isShared_2272_ = v_isSharedCheck_2309_;
goto v_resetjp_2270_;
}
v_resetjp_2270_:
{
uint8_t v___x_2273_; lean_object* v___x_2274_; lean_object* v___y_2275_; uint8_t v___y_2276_; 
v___x_2273_ = 0;
v___x_2274_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_2273_, v_params_2268_, v_a_2250_);
v___y_2275_ = _res.v0;
v___y_2276_ = _res.v1;
}
if (v___y_2276_ == 0)
{
lean_object* v___x_2277_; lean_object* v_fvarId_2278_; lean_object* v_binderName_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2287_; 
lean_dec(v___y_2275_);
v___x_2277_ = lean_array_get(v___x_2274_, v_params_2268_, v___x_2266_);
lean_dec_ref(v_params_2268_);
v_fvarId_2278_ = lean_ctor_get(v___x_2277_, 0);
lean_inc(v_fvarId_2278_);
v_binderName_2279_ = lean_ctor_get(v___x_2277_, 1);
lean_inc(v_binderName_2279_);
lean_dec(v___x_2277_);
v___x_2280_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_2281_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__4));
v___x_2282_ = lean_box(0);
v___x_2283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2283_, 0, v_discr_2254_);
v___x_2284_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5, &l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5_once, _init_l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__5);
v___x_2285_ = lean_array_push(v___x_2284_, v___x_2283_);
if (v_isShared_2272_ == 0)
{
lean_ctor_set_tag(v___x_2271_, 3);
lean_ctor_set(v___x_2271_, 2, v___x_2285_);
lean_ctor_set(v___x_2271_, 1, v___x_2282_);
lean_ctor_set(v___x_2271_, 0, v___x_2281_);
v___x_2287_ = v___x_2271_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2307_; 
v_reuseFailAlloc_2307_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2307_, 0, v___x_2281_);
lean_ctor_set(v_reuseFailAlloc_2307_, 1, v___x_2282_);
lean_ctor_set(v_reuseFailAlloc_2307_, 2, v___x_2285_);
v___x_2287_ = v_reuseFailAlloc_2307_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
lean_object* v___x_2289_; 
if (v_isShared_2258_ == 0)
{
lean_ctor_set(v___x_2257_, 3, v___x_2287_);
lean_ctor_set(v___x_2257_, 2, v___x_2280_);
lean_ctor_set(v___x_2257_, 1, v_binderName_2279_);
lean_ctor_set(v___x_2257_, 0, v_fvarId_2278_);
v___x_2289_ = v___x_2257_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v_fvarId_2278_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v_binderName_2279_);
lean_ctor_set(v_reuseFailAlloc_2306_, 2, v___x_2280_);
lean_ctor_set(v_reuseFailAlloc_2306_, 3, v___x_2287_);
v___x_2289_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
lean_object* v___x_2290_; lean_object* v_lctx_2291_; lean_object* v_nextIdx_2292_; lean_object* v___x_2294_; uint8_t v_isShared_2295_; uint8_t v_isSharedCheck_2305_; 
v___x_2290_ = lean_st_ref_take(v_a_2250_);
v_lctx_2291_ = lean_ctor_get(v___x_2290_, 0);
v_nextIdx_2292_ = lean_ctor_get(v___x_2290_, 1);
v_isSharedCheck_2305_ = !lean_is_exclusive(v___x_2290_);
if (v_isSharedCheck_2305_ == 0)
{
v___x_2294_ = v___x_2290_;
v_isShared_2295_ = v_isSharedCheck_2305_;
goto v_resetjp_2293_;
}
else
{
lean_inc(v_nextIdx_2292_);
lean_inc(v_lctx_2291_);
lean_dec(v___x_2290_);
v___x_2294_ = lean_box(0);
v_isShared_2295_ = v_isSharedCheck_2305_;
goto v_resetjp_2293_;
}
v_resetjp_2293_:
{
lean_object* v___x_2296_; lean_object* v___x_2298_; 
lean_inc_ref(v___x_2289_);
v___x_2296_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2273_, v_lctx_2291_, v___x_2289_);
if (v_isShared_2295_ == 0)
{
lean_ctor_set(v___x_2294_, 0, v___x_2296_);
v___x_2298_ = v___x_2294_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v___x_2296_);
lean_ctor_set(v_reuseFailAlloc_2304_, 1, v_nextIdx_2292_);
v___x_2298_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
lean_object* v___x_2299_; lean_object* v___y_2300_; uint8_t v___y_2301_; 
v___x_2299_ = lean_st_ref_put(v_a_2250_, v___x_2298_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2269_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_);
v___y_2300_ = _res.v0;
v___y_2301_ = _res.v1;
}
if (v___y_2301_ == 0)
{
lean_object* v___x_2302_; uint8_t v_tag_2303_; 
v___x_2302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2302_, 0, v___x_2289_);
lean_ctor_set(v___x_2302_, 1, v___y_2300_);
v_tag_2303_ = 0;
struct lean_results_1 _res = {v___x_2302_, v_tag_2303_};
return _res;
}
else
{
lean_dec_ref(v___x_2289_);
struct lean_results_1 _res = {v___y_2300_, v___y_2301_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2308_; 
lean_del_object(v___x_2271_);
lean_dec_ref(v_code_2269_);
lean_dec_ref(v_params_2268_);
lean_del_object(v___x_2257_);
lean_dec(v_discr_2254_);
v_tag_2308_ = 1;
struct lean_results_1 _res = {v___y_2275_, v_tag_2308_};
return _res;
}
}
}
else
{
lean_object* v___x_2311_; 
lean_dec(v___x_2267_);
lean_del_object(v___x_2257_);
lean_dec(v_discr_2254_);
v___x_2311_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__6, &l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_casesArrayToMono___redArg___closed__6);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2311_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_);
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__2(void){
_start:
{
lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2318_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__1));
v___x_2319_ = lean_unsigned_to_nat(2u);
v___x_2320_ = lean_unsigned_to_nat(192u);
v___x_2321_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__0));
v___x_2322_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_2323_ = l_mkPanicMessageWithDecl(v___x_2322_, v___x_2321_, v___x_2320_, v___x_2319_, v___x_2318_);
return v___x_2323_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__5(void){
_start:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; 
v___x_2325_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__12));
v___x_2326_ = lean_unsigned_to_nat(34u);
v___x_2327_ = lean_unsigned_to_nat(193u);
v___x_2328_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__0));
v___x_2329_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__10));
v___x_2330_ = l_mkPanicMessageWithDecl(v___x_2329_, v___x_2328_, v___x_2327_, v___x_2326_, v___x_2325_);
return v___x_2330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesUIntToMono___redArg(lean_object* v_c_2331_, lean_object* v_uintName_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_){
_start:
{
lean_object* v_discr_2339_; lean_object* v_alts_2340_; lean_object* v___x_2342_; uint8_t v_isShared_2343_; uint8_t v_isSharedCheck_2400_; 
v_discr_2339_ = lean_ctor_get(v_c_2331_, 2);
v_alts_2340_ = lean_ctor_get(v_c_2331_, 3);
v_isSharedCheck_2400_ = !lean_is_exclusive(v_c_2331_);
if (v_isSharedCheck_2400_ == 0)
{
lean_object* v_unused_2401_; lean_object* v_unused_2402_; 
v_unused_2401_ = lean_ctor_get(v_c_2331_, 1);
lean_dec(v_unused_2401_);
v_unused_2402_ = lean_ctor_get(v_c_2331_, 0);
lean_dec(v_unused_2402_);
v___x_2342_ = v_c_2331_;
v_isShared_2343_ = v_isSharedCheck_2400_;
goto v_resetjp_2341_;
}
else
{
lean_inc(v_alts_2340_);
lean_inc(v_discr_2339_);
lean_dec(v_c_2331_);
v___x_2342_ = lean_box(0);
v_isShared_2343_ = v_isSharedCheck_2400_;
goto v_resetjp_2341_;
}
v_resetjp_2341_:
{
lean_object* v___x_2344_; lean_object* v___x_2345_; uint8_t v___x_2346_; 
v___x_2344_ = lean_array_get_size(v_alts_2340_);
v___x_2345_ = lean_unsigned_to_nat(1u);
v___x_2346_ = lean_nat_dec_eq(v___x_2344_, v___x_2345_);
if (v___x_2346_ == 0)
{
lean_object* v___x_2347_; 
lean_del_object(v___x_2342_);
lean_dec_ref(v_alts_2340_);
lean_dec(v_discr_2339_);
lean_dec(v_uintName_2332_);
v___x_2347_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__2, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__2);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2347_, v_a_2333_, v_a_2334_, v_a_2335_, v_a_2336_, v_a_2337_);
}
else
{
lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2350_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__5___closed__0);
v___x_2351_ = lean_unsigned_to_nat(0u);
v___x_2352_ = lean_array_get(v___x_2350_, v_alts_2340_, v___x_2351_);
lean_dec_ref(v_alts_2340_);
if (lean_obj_tag(v___x_2352_) == 0)
{
lean_object* v_params_2353_; lean_object* v_code_2354_; lean_object* v___x_2356_; uint8_t v_isShared_2357_; uint8_t v_isSharedCheck_2395_; 
v_params_2353_ = lean_ctor_get(v___x_2352_, 1);
v_code_2354_ = lean_ctor_get(v___x_2352_, 2);
v_isSharedCheck_2395_ = !lean_is_exclusive(v___x_2352_);
if (v_isSharedCheck_2395_ == 0)
{
lean_object* v_unused_2396_; 
v_unused_2396_ = lean_ctor_get(v___x_2352_, 0);
lean_dec(v_unused_2396_);
v___x_2356_ = v___x_2352_;
v_isShared_2357_ = v_isSharedCheck_2395_;
goto v_resetjp_2355_;
}
else
{
lean_inc(v_code_2354_);
lean_inc(v_params_2353_);
lean_dec(v___x_2352_);
v___x_2356_ = lean_box(0);
v_isShared_2357_ = v_isSharedCheck_2395_;
goto v_resetjp_2355_;
}
v_resetjp_2355_:
{
uint8_t v___x_2358_; lean_object* v___x_2359_; lean_object* v___y_2360_; uint8_t v___y_2361_; 
v___x_2358_ = 0;
v___x_2359_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_2358_, v_params_2353_, v_a_2335_);
v___y_2360_ = _res.v0;
v___y_2361_ = _res.v1;
}
if (v___y_2361_ == 0)
{
lean_object* v___x_2362_; lean_object* v_fvarId_2363_; lean_object* v_binderName_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2373_; 
lean_dec(v___y_2360_);
v___x_2362_ = lean_array_get(v___x_2359_, v_params_2353_, v___x_2351_);
lean_dec_ref(v_params_2353_);
v_fvarId_2363_ = lean_ctor_get(v___x_2362_, 0);
lean_inc(v_fvarId_2363_);
v_binderName_2364_ = lean_ctor_get(v___x_2362_, 1);
lean_inc(v_binderName_2364_);
lean_dec(v___x_2362_);
v___x_2365_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_2366_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__4));
v___x_2367_ = l_Lean_Name_str___override(v_uintName_2332_, v___x_2366_);
v___x_2368_ = lean_box(0);
v___x_2369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2369_, 0, v_discr_2339_);
v___x_2370_ = lean_mk_empty_array_with_capacity(v___x_2345_);
v___x_2371_ = lean_array_push(v___x_2370_, v___x_2369_);
if (v_isShared_2357_ == 0)
{
lean_ctor_set_tag(v___x_2356_, 3);
lean_ctor_set(v___x_2356_, 2, v___x_2371_);
lean_ctor_set(v___x_2356_, 1, v___x_2368_);
lean_ctor_set(v___x_2356_, 0, v___x_2367_);
v___x_2373_ = v___x_2356_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v___x_2367_);
lean_ctor_set(v_reuseFailAlloc_2393_, 1, v___x_2368_);
lean_ctor_set(v_reuseFailAlloc_2393_, 2, v___x_2371_);
v___x_2373_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
lean_object* v___x_2375_; 
if (v_isShared_2343_ == 0)
{
lean_ctor_set(v___x_2342_, 3, v___x_2373_);
lean_ctor_set(v___x_2342_, 2, v___x_2365_);
lean_ctor_set(v___x_2342_, 1, v_binderName_2364_);
lean_ctor_set(v___x_2342_, 0, v_fvarId_2363_);
v___x_2375_ = v___x_2342_;
goto v_reusejp_2374_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v_fvarId_2363_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v_binderName_2364_);
lean_ctor_set(v_reuseFailAlloc_2392_, 2, v___x_2365_);
lean_ctor_set(v_reuseFailAlloc_2392_, 3, v___x_2373_);
v___x_2375_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2374_;
}
v_reusejp_2374_:
{
lean_object* v___x_2376_; lean_object* v_lctx_2377_; lean_object* v_nextIdx_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2391_; 
v___x_2376_ = lean_st_ref_take(v_a_2335_);
v_lctx_2377_ = lean_ctor_get(v___x_2376_, 0);
v_nextIdx_2378_ = lean_ctor_get(v___x_2376_, 1);
v_isSharedCheck_2391_ = !lean_is_exclusive(v___x_2376_);
if (v_isSharedCheck_2391_ == 0)
{
v___x_2380_ = v___x_2376_;
v_isShared_2381_ = v_isSharedCheck_2391_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_nextIdx_2378_);
lean_inc(v_lctx_2377_);
lean_dec(v___x_2376_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2391_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v___x_2382_; lean_object* v___x_2384_; 
lean_inc_ref(v___x_2375_);
v___x_2382_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2358_, v_lctx_2377_, v___x_2375_);
if (v_isShared_2381_ == 0)
{
lean_ctor_set(v___x_2380_, 0, v___x_2382_);
v___x_2384_ = v___x_2380_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v___x_2382_);
lean_ctor_set(v_reuseFailAlloc_2390_, 1, v_nextIdx_2378_);
v___x_2384_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
lean_object* v___x_2385_; lean_object* v___y_2386_; uint8_t v___y_2387_; 
v___x_2385_ = lean_st_ref_put(v_a_2335_, v___x_2384_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2354_, v_a_2333_, v_a_2334_, v_a_2335_, v_a_2336_, v_a_2337_);
v___y_2386_ = _res.v0;
v___y_2387_ = _res.v1;
}
if (v___y_2387_ == 0)
{
lean_object* v___x_2388_; uint8_t v_tag_2389_; 
v___x_2388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2388_, 0, v___x_2375_);
lean_ctor_set(v___x_2388_, 1, v___y_2386_);
v_tag_2389_ = 0;
struct lean_results_1 _res = {v___x_2388_, v_tag_2389_};
return _res;
}
else
{
lean_dec_ref(v___x_2375_);
struct lean_results_1 _res = {v___y_2386_, v___y_2387_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2394_; 
lean_del_object(v___x_2356_);
lean_dec_ref(v_code_2354_);
lean_dec_ref(v_params_2353_);
lean_del_object(v___x_2342_);
lean_dec(v_discr_2339_);
lean_dec(v_uintName_2332_);
v_tag_2394_ = 1;
struct lean_results_1 _res = {v___y_2360_, v_tag_2394_};
return _res;
}
}
}
else
{
lean_object* v___x_2397_; 
lean_dec(v___x_2352_);
lean_del_object(v___x_2342_);
lean_dec(v_discr_2339_);
lean_dec(v_uintName_2332_);
v___x_2397_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__5, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__5_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__5);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2397_, v_a_2333_, v_a_2334_, v_a_2335_, v_a_2336_, v_a_2337_);
}
}
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1(void){
_start:
{
lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; 
v___x_2403_ = lean_box(0);
v___x_2404_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__0));
v___x_2405_ = l_Lean_mkConst(v___x_2404_, v___x_2403_);
return v___x_2405_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__6(void){
_start:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; 
v___x_2412_ = lean_box(0);
v___x_2413_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__3));
v___x_2414_ = l_Lean_mkConst(v___x_2413_, v___x_2412_);
return v___x_2414_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__7(void){
_start:
{
lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; 
v___x_2425_ = lean_box(0);
v___x_2426_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__6));
v___x_2427_ = l_Lean_mkConst(v___x_2426_, v___x_2425_);
return v___x_2427_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18(lean_object* v___x_2460_, size_t v_sz_2461_, size_t v_i_2462_, lean_object* v_bs_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_){
_start:
{
uint8_t v___x_2470_; 
v___x_2470_ = lean_usize_dec_lt(v_i_2462_, v_sz_2461_);
if (v___x_2470_ == 0)
{
uint8_t v_tag_2471_; 
lean_dec(v___x_2460_);
v_tag_2471_ = 0;
struct lean_results_1 _res = {v_bs_2463_, v_tag_2471_};
return _res;
}
else
{
lean_object* v_v_2472_; lean_object* v___x_2473_; lean_object* v_bs_x27_2474_; lean_object* v_a_2476_; 
v_v_2472_ = lean_array_uget(v_bs_2463_, v_i_2462_);
v___x_2473_ = lean_unsigned_to_nat(0u);
v_bs_x27_2474_ = lean_array_uset(v_bs_2463_, v_i_2462_, v___x_2473_);
if (lean_obj_tag(v_v_2472_) == 0)
{
lean_object* v_ctorName_2482_; lean_object* v_params_2483_; lean_object* v_code_2484_; lean_object* v___x_2486_; uint8_t v_isShared_2487_; uint8_t v_isSharedCheck_2577_; 
v_ctorName_2482_ = lean_ctor_get(v_v_2472_, 0);
v_params_2483_ = lean_ctor_get(v_v_2472_, 1);
v_code_2484_ = lean_ctor_get(v_v_2472_, 2);
v_isSharedCheck_2577_ = !lean_is_exclusive(v_v_2472_);
if (v_isSharedCheck_2577_ == 0)
{
v___x_2486_ = v_v_2472_;
v_isShared_2487_ = v_isSharedCheck_2577_;
goto v_resetjp_2485_;
}
else
{
lean_inc(v_code_2484_);
lean_inc(v_params_2483_);
lean_inc(v_ctorName_2482_);
lean_dec(v_v_2472_);
v___x_2486_ = lean_box(0);
v_isShared_2487_ = v_isSharedCheck_2577_;
goto v_resetjp_2485_;
}
v_resetjp_2485_:
{
uint8_t v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___y_2492_; uint8_t v___y_2493_; 
v___x_2488_ = 0;
v___x_2489_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
v___x_2490_ = lean_box(0);
v___x_2491_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_2488_, v_params_2483_, v___y_2466_);
v___y_2492_ = _res.v0;
v___y_2493_ = _res.v1;
}
if (v___y_2493_ == 0)
{
lean_object* v___x_2494_; lean_object* v___x_2495_; uint8_t v___x_2496_; 
lean_dec(v___y_2492_);
v___x_2494_ = lean_array_get(v___x_2489_, v_params_2483_, v___x_2473_);
lean_dec_ref(v_params_2483_);
v___x_2495_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__1));
v___x_2496_ = lean_name_eq(v_ctorName_2482_, v___x_2495_);
lean_dec(v_ctorName_2482_);
if (v___x_2496_ == 0)
{
lean_object* v_fvarId_2497_; lean_object* v_binderName_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v_lctx_2506_; lean_object* v_nextIdx_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2525_; 
v_fvarId_2497_ = lean_ctor_get(v___x_2494_, 0);
lean_inc(v_fvarId_2497_);
v_binderName_2498_ = lean_ctor_get(v___x_2494_, 1);
lean_inc(v_binderName_2498_);
lean_dec(v___x_2494_);
v___x_2499_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__3));
v___x_2500_ = lean_unsigned_to_nat(1u);
v___x_2501_ = lean_mk_empty_array_with_capacity(v___x_2500_);
lean_inc(v___x_2460_);
v___x_2502_ = lean_array_push(v___x_2501_, v___x_2460_);
v___x_2503_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2499_);
lean_ctor_set(v___x_2503_, 1, v___x_2490_);
lean_ctor_set(v___x_2503_, 2, v___x_2502_);
v___x_2504_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2504_, 0, v_fvarId_2497_);
lean_ctor_set(v___x_2504_, 1, v_binderName_2498_);
lean_ctor_set(v___x_2504_, 2, v___x_2491_);
lean_ctor_set(v___x_2504_, 3, v___x_2503_);
v___x_2505_ = lean_st_ref_take(v___y_2466_);
v_lctx_2506_ = lean_ctor_get(v___x_2505_, 0);
v_nextIdx_2507_ = lean_ctor_get(v___x_2505_, 1);
v_isSharedCheck_2525_ = !lean_is_exclusive(v___x_2505_);
if (v_isSharedCheck_2525_ == 0)
{
v___x_2509_ = v___x_2505_;
v_isShared_2510_ = v_isSharedCheck_2525_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_nextIdx_2507_);
lean_inc(v_lctx_2506_);
lean_dec(v___x_2505_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2525_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v___x_2511_; lean_object* v___x_2513_; 
lean_inc_ref(v___x_2504_);
v___x_2511_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2488_, v_lctx_2506_, v___x_2504_);
if (v_isShared_2510_ == 0)
{
lean_ctor_set(v___x_2509_, 0, v___x_2511_);
v___x_2513_ = v___x_2509_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v___x_2511_);
lean_ctor_set(v_reuseFailAlloc_2524_, 1, v_nextIdx_2507_);
v___x_2513_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
lean_object* v___x_2514_; lean_object* v___y_2515_; uint8_t v___y_2516_; 
v___x_2514_ = lean_st_ref_put(v___y_2466_, v___x_2513_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2484_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
v___y_2515_ = _res.v0;
v___y_2516_ = _res.v1;
}
if (v___y_2516_ == 0)
{
lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2521_; 
v___x_2517_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__10));
v___x_2518_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__2));
v___x_2519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2519_, 0, v___x_2504_);
lean_ctor_set(v___x_2519_, 1, v___y_2515_);
if (v_isShared_2487_ == 0)
{
lean_ctor_set(v___x_2486_, 2, v___x_2519_);
lean_ctor_set(v___x_2486_, 1, v___x_2518_);
lean_ctor_set(v___x_2486_, 0, v___x_2517_);
v___x_2521_ = v___x_2486_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v___x_2517_);
lean_ctor_set(v_reuseFailAlloc_2522_, 1, v___x_2518_);
lean_ctor_set(v_reuseFailAlloc_2522_, 2, v___x_2519_);
v___x_2521_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
v_a_2476_ = v___x_2521_;
goto v___jp_2475_;
}
}
else
{
uint8_t v_tag_2523_; 
lean_dec_ref_known(v___x_2504_, 4);
lean_del_object(v___x_2486_);
lean_dec_ref(v_bs_x27_2474_);
lean_dec(v___x_2460_);
v_tag_2523_ = 1;
struct lean_results_1 _res = {v___y_2515_, v_tag_2523_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___y_2532_; uint8_t v___y_2533_; 
v___x_2526_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__5));
v___x_2527_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___closed__3));
v___x_2528_ = lean_unsigned_to_nat(1u);
v___x_2529_ = lean_mk_empty_array_with_capacity(v___x_2528_);
lean_inc(v___x_2460_);
v___x_2530_ = lean_array_push(v___x_2529_, v___x_2460_);
v___x_2531_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2531_, 0, v___x_2527_);
lean_ctor_set(v___x_2531_, 1, v___x_2490_);
lean_ctor_set(v___x_2531_, 2, v___x_2530_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2488_, v___x_2526_, v___x_2491_, v___x_2531_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
v___y_2532_ = _res.v0;
v___y_2533_ = _res.v1;
}
if (v___y_2533_ == 0)
{
lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___y_2536_; uint8_t v___y_2537_; 
v___x_2534_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__4));
v___x_2535_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__6));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2488_, v___x_2534_, v___x_2491_, v___x_2535_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
v___y_2536_ = _res.v0;
v___y_2537_ = _res.v1;
}
if (v___y_2537_ == 0)
{
lean_object* v_fvarId_2538_; lean_object* v_binderName_2539_; lean_object* v_fvarId_2540_; lean_object* v_fvarId_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v_lctx_2552_; lean_object* v_nextIdx_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2573_; 
v_fvarId_2538_ = lean_ctor_get(v___x_2494_, 0);
lean_inc(v_fvarId_2538_);
v_binderName_2539_ = lean_ctor_get(v___x_2494_, 1);
lean_inc(v_binderName_2539_);
lean_dec(v___x_2494_);
v_fvarId_2540_ = lean_ctor_get(v___y_2532_, 0);
v_fvarId_2541_ = lean_ctor_get(v___y_2536_, 0);
v___x_2542_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__8));
lean_inc(v_fvarId_2540_);
v___x_2543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2543_, 0, v_fvarId_2540_);
lean_inc(v_fvarId_2541_);
v___x_2544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2544_, 0, v_fvarId_2541_);
v___x_2545_ = lean_unsigned_to_nat(2u);
v___x_2546_ = lean_mk_empty_array_with_capacity(v___x_2545_);
v___x_2547_ = lean_array_push(v___x_2546_, v___x_2543_);
v___x_2548_ = lean_array_push(v___x_2547_, v___x_2544_);
v___x_2549_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2542_);
lean_ctor_set(v___x_2549_, 1, v___x_2490_);
lean_ctor_set(v___x_2549_, 2, v___x_2548_);
v___x_2550_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2550_, 0, v_fvarId_2538_);
lean_ctor_set(v___x_2550_, 1, v_binderName_2539_);
lean_ctor_set(v___x_2550_, 2, v___x_2491_);
lean_ctor_set(v___x_2550_, 3, v___x_2549_);
v___x_2551_ = lean_st_ref_take(v___y_2466_);
v_lctx_2552_ = lean_ctor_get(v___x_2551_, 0);
v_nextIdx_2553_ = lean_ctor_get(v___x_2551_, 1);
v_isSharedCheck_2573_ = !lean_is_exclusive(v___x_2551_);
if (v_isSharedCheck_2573_ == 0)
{
v___x_2555_ = v___x_2551_;
v_isShared_2556_ = v_isSharedCheck_2573_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_nextIdx_2553_);
lean_inc(v_lctx_2552_);
lean_dec(v___x_2551_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2573_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v___x_2557_; lean_object* v___x_2559_; 
lean_inc_ref(v___x_2550_);
v___x_2557_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2488_, v_lctx_2552_, v___x_2550_);
if (v_isShared_2556_ == 0)
{
lean_ctor_set(v___x_2555_, 0, v___x_2557_);
v___x_2559_ = v___x_2555_;
goto v_reusejp_2558_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v___x_2557_);
lean_ctor_set(v_reuseFailAlloc_2572_, 1, v_nextIdx_2553_);
v___x_2559_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2558_;
}
v_reusejp_2558_:
{
lean_object* v___x_2560_; lean_object* v___y_2561_; uint8_t v___y_2562_; 
v___x_2560_ = lean_st_ref_put(v___y_2466_, v___x_2559_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2484_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
v___y_2561_ = _res.v0;
v___y_2562_ = _res.v1;
}
if (v___y_2562_ == 0)
{
lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2569_; 
v___x_2563_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__1));
v___x_2564_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__2));
v___x_2565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2565_, 0, v___x_2550_);
lean_ctor_set(v___x_2565_, 1, v___y_2561_);
v___x_2566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2566_, 0, v___y_2536_);
lean_ctor_set(v___x_2566_, 1, v___x_2565_);
v___x_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2567_, 0, v___y_2532_);
lean_ctor_set(v___x_2567_, 1, v___x_2566_);
if (v_isShared_2487_ == 0)
{
lean_ctor_set(v___x_2486_, 2, v___x_2567_);
lean_ctor_set(v___x_2486_, 1, v___x_2564_);
lean_ctor_set(v___x_2486_, 0, v___x_2563_);
v___x_2569_ = v___x_2486_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v___x_2563_);
lean_ctor_set(v_reuseFailAlloc_2570_, 1, v___x_2564_);
lean_ctor_set(v_reuseFailAlloc_2570_, 2, v___x_2567_);
v___x_2569_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
v_a_2476_ = v___x_2569_;
goto v___jp_2475_;
}
}
else
{
uint8_t v_tag_2571_; 
lean_dec_ref_known(v___x_2550_, 4);
lean_dec(v___y_2536_);
lean_dec(v___y_2532_);
lean_del_object(v___x_2486_);
lean_dec_ref(v_bs_x27_2474_);
lean_dec(v___x_2460_);
v_tag_2571_ = 1;
struct lean_results_1 _res = {v___y_2561_, v_tag_2571_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2574_; 
lean_dec(v___y_2532_);
lean_dec(v___x_2494_);
lean_del_object(v___x_2486_);
lean_dec_ref(v_code_2484_);
lean_dec_ref(v_bs_x27_2474_);
lean_dec(v___x_2460_);
v_tag_2574_ = 1;
struct lean_results_1 _res = {v___y_2536_, v_tag_2574_};
return _res;
}
}
else
{
uint8_t v_tag_2575_; 
lean_dec(v___x_2494_);
lean_del_object(v___x_2486_);
lean_dec_ref(v_code_2484_);
lean_dec_ref(v_bs_x27_2474_);
lean_dec(v___x_2460_);
v_tag_2575_ = 1;
struct lean_results_1 _res = {v___y_2532_, v_tag_2575_};
return _res;
}
}
}
else
{
uint8_t v_tag_2576_; 
lean_del_object(v___x_2486_);
lean_dec_ref(v_code_2484_);
lean_dec_ref(v_params_2483_);
lean_dec(v_ctorName_2482_);
lean_dec_ref(v_bs_x27_2474_);
lean_dec(v___x_2460_);
v_tag_2576_ = 1;
struct lean_results_1 _res = {v___y_2492_, v_tag_2576_};
return _res;
}
}
}
else
{
lean_object* v_code_2578_; lean_object* v___y_2579_; uint8_t v___y_2580_; 
v_code_2578_ = lean_ctor_get(v_v_2472_, 0);
lean_inc_ref(v_code_2578_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2578_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
v___y_2579_ = _res.v0;
v___y_2580_ = _res.v1;
}
if (v___y_2580_ == 0)
{
lean_object* v___x_2581_; 
v___x_2581_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_2472_, v___y_2579_);
v_a_2476_ = v___x_2581_;
goto v___jp_2475_;
}
else
{
uint8_t v_tag_2582_; 
lean_dec_ref_known(v_v_2472_, 1);
lean_dec_ref(v_bs_x27_2474_);
lean_dec(v___x_2460_);
v_tag_2582_ = 1;
struct lean_results_1 _res = {v___y_2579_, v_tag_2582_};
return _res;
}
}
v___jp_2475_:
{
size_t v___x_2477_; size_t v___x_2478_; lean_object* v___x_2479_; 
v___x_2477_ = ((size_t)1ULL);
v___x_2478_ = lean_usize_add(v_i_2462_, v___x_2477_);
v___x_2479_ = lean_array_uset(v_bs_x27_2474_, v_i_2462_, v_a_2476_);
v_i_2462_ = v___x_2478_;
v_bs_2463_ = v___x_2479_;
goto _start;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesIntToMono___redArg(lean_object* v_c_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_){
_start:
{
lean_object* v_resultType_2590_; lean_object* v_discr_2591_; lean_object* v_alts_2592_; lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2648_; 
v_resultType_2590_ = lean_ctor_get(v_c_2583_, 1);
v_discr_2591_ = lean_ctor_get(v_c_2583_, 2);
v_alts_2592_ = lean_ctor_get(v_c_2583_, 3);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_c_2583_);
if (v_isSharedCheck_2648_ == 0)
{
lean_object* v_unused_2649_; 
v_unused_2649_ = lean_ctor_get(v_c_2583_, 0);
lean_dec(v_unused_2649_);
v___x_2594_ = v_c_2583_;
v_isShared_2595_ = v_isSharedCheck_2648_;
goto v_resetjp_2593_;
}
else
{
lean_inc(v_alts_2592_);
lean_inc(v_discr_2591_);
lean_inc(v_resultType_2590_);
lean_dec(v_c_2583_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2648_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
uint8_t v___x_2596_; lean_object* v___y_2597_; uint8_t v___y_2598_; 
v___x_2596_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_resultType_2590_, v_a_2587_, v_a_2588_);
v___y_2597_ = _res.v0;
v___y_2598_ = _res.v1;
}
lean_dec_ref(v_resultType_2590_);
if (v___y_2598_ == 0)
{
lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___y_2603_; uint8_t v___y_2604_; 
v___x_2599_ = lean_box(0);
v___x_2600_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1);
v___x_2601_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__1));
v___x_2602_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__15));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2596_, v___x_2601_, v___x_2600_, v___x_2602_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
v___y_2603_ = _res.v0;
v___y_2604_ = _res.v1;
}
if (v___y_2604_ == 0)
{
lean_object* v_fvarId_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___y_2614_; uint8_t v___y_2615_; 
v_fvarId_2605_ = lean_ctor_get(v___y_2603_, 0);
v___x_2606_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__5));
v___x_2607_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__6, &l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__6);
v___x_2608_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__8));
lean_inc(v_fvarId_2605_);
v___x_2609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2609_, 0, v_fvarId_2605_);
v___x_2610_ = lean_unsigned_to_nat(1u);
v___x_2611_ = lean_mk_empty_array_with_capacity(v___x_2610_);
v___x_2612_ = lean_array_push(v___x_2611_, v___x_2609_);
v___x_2613_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2613_, 0, v___x_2608_);
lean_ctor_set(v___x_2613_, 1, v___x_2599_);
lean_ctor_set(v___x_2613_, 2, v___x_2612_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2596_, v___x_2606_, v___x_2607_, v___x_2613_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
v___y_2614_ = _res.v0;
v___y_2615_ = _res.v1;
}
if (v___y_2615_ == 0)
{
lean_object* v_fvarId_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___y_2628_; uint8_t v___y_2629_; 
v_fvarId_2616_ = lean_ctor_get(v___y_2614_, 0);
v___x_2617_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__10));
v___x_2618_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__6));
v___x_2619_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__7, &l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__7_once, _init_l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__7);
v___x_2620_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__12));
v___x_2621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2621_, 0, v_discr_2591_);
lean_inc(v_fvarId_2616_);
v___x_2622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2622_, 0, v_fvarId_2616_);
v___x_2623_ = lean_unsigned_to_nat(2u);
v___x_2624_ = lean_mk_empty_array_with_capacity(v___x_2623_);
lean_inc_ref(v___x_2621_);
v___x_2625_ = lean_array_push(v___x_2624_, v___x_2621_);
v___x_2626_ = lean_array_push(v___x_2625_, v___x_2622_);
v___x_2627_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2627_, 0, v___x_2620_);
lean_ctor_set(v___x_2627_, 1, v___x_2599_);
lean_ctor_set(v___x_2627_, 2, v___x_2626_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2596_, v___x_2617_, v___x_2619_, v___x_2627_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
v___y_2628_ = _res.v0;
v___y_2629_ = _res.v1;
}
if (v___y_2629_ == 0)
{
size_t v_sz_2630_; size_t v___x_2631_; lean_object* v___y_2632_; uint8_t v___y_2633_; 
v_sz_2630_ = lean_array_size(v_alts_2592_);
v___x_2631_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18(v___x_2621_, v_sz_2630_, v___x_2631_, v_alts_2592_, v_a_2584_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
v___y_2632_ = _res.v0;
v___y_2633_ = _res.v1;
}
if (v___y_2633_ == 0)
{
lean_object* v_fvarId_2634_; lean_object* v___x_2636_; 
v_fvarId_2634_ = lean_ctor_get(v___y_2628_, 0);
lean_inc(v_fvarId_2634_);
if (v_isShared_2595_ == 0)
{
lean_ctor_set(v___x_2594_, 3, v___y_2632_);
lean_ctor_set(v___x_2594_, 2, v_fvarId_2634_);
lean_ctor_set(v___x_2594_, 1, v___y_2597_);
lean_ctor_set(v___x_2594_, 0, v___x_2618_);
v___x_2636_ = v___x_2594_;
goto v_reusejp_2635_;
}
else
{
lean_object* v_reuseFailAlloc_2642_; 
v_reuseFailAlloc_2642_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2642_, 0, v___x_2618_);
lean_ctor_set(v_reuseFailAlloc_2642_, 1, v___y_2597_);
lean_ctor_set(v_reuseFailAlloc_2642_, 2, v_fvarId_2634_);
lean_ctor_set(v_reuseFailAlloc_2642_, 3, v___y_2632_);
v___x_2636_ = v_reuseFailAlloc_2642_;
goto v_reusejp_2635_;
}
v_reusejp_2635_:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; uint8_t v_tag_2641_; 
v___x_2637_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2636_);
v___x_2638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2638_, 0, v___y_2628_);
lean_ctor_set(v___x_2638_, 1, v___x_2637_);
v___x_2639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2639_, 0, v___y_2614_);
lean_ctor_set(v___x_2639_, 1, v___x_2638_);
v___x_2640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2640_, 0, v___y_2603_);
lean_ctor_set(v___x_2640_, 1, v___x_2639_);
v_tag_2641_ = 0;
struct lean_results_1 _res = {v___x_2640_, v_tag_2641_};
return _res;
}
}
else
{
uint8_t v_tag_2643_; 
lean_dec(v___y_2628_);
lean_dec(v___y_2614_);
lean_dec(v___y_2603_);
lean_dec(v___y_2597_);
lean_del_object(v___x_2594_);
v_tag_2643_ = 1;
struct lean_results_1 _res = {v___y_2632_, v_tag_2643_};
return _res;
}
}
else
{
uint8_t v_tag_2644_; 
lean_dec_ref_known(v___x_2621_, 1);
lean_dec(v___y_2614_);
lean_dec(v___y_2603_);
lean_dec(v___y_2597_);
lean_del_object(v___x_2594_);
lean_dec_ref(v_alts_2592_);
v_tag_2644_ = 1;
struct lean_results_1 _res = {v___y_2628_, v_tag_2644_};
return _res;
}
}
else
{
uint8_t v_tag_2645_; 
lean_dec(v___y_2603_);
lean_dec(v___y_2597_);
lean_del_object(v___x_2594_);
lean_dec_ref(v_alts_2592_);
lean_dec(v_discr_2591_);
v_tag_2645_ = 1;
struct lean_results_1 _res = {v___y_2614_, v_tag_2645_};
return _res;
}
}
else
{
uint8_t v_tag_2646_; 
lean_dec(v___y_2597_);
lean_del_object(v___x_2594_);
lean_dec_ref(v_alts_2592_);
lean_dec(v_discr_2591_);
v_tag_2646_ = 1;
struct lean_results_1 _res = {v___y_2603_, v_tag_2646_};
return _res;
}
}
else
{
uint8_t v_tag_2647_; 
lean_del_object(v___x_2594_);
lean_dec_ref(v_alts_2592_);
lean_dec(v_discr_2591_);
v_tag_2647_ = 1;
struct lean_results_1 _res = {v___y_2597_, v_tag_2647_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20(lean_object* v___x_2659_, size_t v_sz_2660_, size_t v_i_2661_, lean_object* v_bs_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
uint8_t v___x_2669_; 
v___x_2669_ = lean_usize_dec_lt(v_i_2661_, v_sz_2660_);
if (v___x_2669_ == 0)
{
uint8_t v_tag_2670_; 
lean_dec(v___x_2659_);
v_tag_2670_ = 0;
struct lean_results_1 _res = {v_bs_2662_, v_tag_2670_};
return _res;
}
else
{
lean_object* v_v_2671_; lean_object* v___x_2672_; lean_object* v_bs_x27_2673_; lean_object* v_a_2675_; 
v_v_2671_ = lean_array_uget(v_bs_2662_, v_i_2661_);
v___x_2672_ = lean_unsigned_to_nat(0u);
v_bs_x27_2673_ = lean_array_uset(v_bs_2662_, v_i_2661_, v___x_2672_);
if (lean_obj_tag(v_v_2671_) == 0)
{
lean_object* v_ctorName_2681_; lean_object* v_params_2682_; lean_object* v_code_2683_; lean_object* v___x_2685_; uint8_t v_isShared_2686_; uint8_t v_isSharedCheck_2743_; 
v_ctorName_2681_ = lean_ctor_get(v_v_2671_, 0);
v_params_2682_ = lean_ctor_get(v_v_2671_, 1);
v_code_2683_ = lean_ctor_get(v_v_2671_, 2);
v_isSharedCheck_2743_ = !lean_is_exclusive(v_v_2671_);
if (v_isSharedCheck_2743_ == 0)
{
v___x_2685_ = v_v_2671_;
v_isShared_2686_ = v_isSharedCheck_2743_;
goto v_resetjp_2684_;
}
else
{
lean_inc(v_code_2683_);
lean_inc(v_params_2682_);
lean_inc(v_ctorName_2681_);
lean_dec(v_v_2671_);
v___x_2685_ = lean_box(0);
v_isShared_2686_ = v_isSharedCheck_2743_;
goto v_resetjp_2684_;
}
v_resetjp_2684_:
{
uint8_t v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___y_2691_; uint8_t v___y_2692_; 
v___x_2687_ = 0;
v___x_2688_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3, &l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_casesUIntToMono___redArg___closed__3);
v___x_2689_ = lean_box(0);
v___x_2690_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___x_2687_, v_params_2682_, v___y_2665_);
v___y_2691_ = _res.v0;
v___y_2692_ = _res.v1;
}
if (v___y_2692_ == 0)
{
lean_object* v___x_2693_; uint8_t v___x_2694_; 
lean_dec(v___y_2691_);
v___x_2693_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__9));
v___x_2694_ = lean_name_eq(v_ctorName_2681_, v___x_2693_);
lean_dec(v_ctorName_2681_);
if (v___x_2694_ == 0)
{
lean_object* v___y_2695_; uint8_t v___y_2696_; 
lean_dec_ref(v_params_2682_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2683_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
if (v___y_2696_ == 0)
{
lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2700_; 
v___x_2697_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__1));
v___x_2698_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__2));
if (v_isShared_2686_ == 0)
{
lean_ctor_set(v___x_2685_, 2, v___y_2695_);
lean_ctor_set(v___x_2685_, 1, v___x_2698_);
lean_ctor_set(v___x_2685_, 0, v___x_2697_);
v___x_2700_ = v___x_2685_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v___x_2697_);
lean_ctor_set(v_reuseFailAlloc_2701_, 1, v___x_2698_);
lean_ctor_set(v_reuseFailAlloc_2701_, 2, v___y_2695_);
v___x_2700_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
v_a_2675_ = v___x_2700_;
goto v___jp_2674_;
}
}
else
{
uint8_t v_tag_2702_; 
lean_del_object(v___x_2685_);
lean_dec_ref(v_bs_x27_2673_);
lean_dec(v___x_2659_);
v_tag_2702_ = 1;
struct lean_results_1 _res = {v___y_2695_, v_tag_2702_};
return _res;
}
}
else
{
lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___y_2706_; uint8_t v___y_2707_; 
v___x_2703_ = lean_array_get(v___x_2688_, v_params_2682_, v___x_2672_);
lean_dec_ref(v_params_2682_);
v___x_2704_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__4));
v___x_2705_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__6));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2687_, v___x_2704_, v___x_2690_, v___x_2705_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v___y_2706_ = _res.v0;
v___y_2707_ = _res.v1;
}
if (v___y_2707_ == 0)
{
lean_object* v_fvarId_2708_; lean_object* v_binderName_2709_; lean_object* v_fvarId_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v_lctx_2720_; lean_object* v_nextIdx_2721_; lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2740_; 
v_fvarId_2708_ = lean_ctor_get(v___x_2703_, 0);
lean_inc(v_fvarId_2708_);
v_binderName_2709_ = lean_ctor_get(v___x_2703_, 1);
lean_inc(v_binderName_2709_);
lean_dec(v___x_2703_);
v_fvarId_2710_ = lean_ctor_get(v___y_2706_, 0);
v___x_2711_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__8));
lean_inc(v_fvarId_2710_);
v___x_2712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2712_, 0, v_fvarId_2710_);
v___x_2713_ = lean_unsigned_to_nat(2u);
v___x_2714_ = lean_mk_empty_array_with_capacity(v___x_2713_);
lean_inc(v___x_2659_);
v___x_2715_ = lean_array_push(v___x_2714_, v___x_2659_);
v___x_2716_ = lean_array_push(v___x_2715_, v___x_2712_);
v___x_2717_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2717_, 0, v___x_2711_);
lean_ctor_set(v___x_2717_, 1, v___x_2689_);
lean_ctor_set(v___x_2717_, 2, v___x_2716_);
v___x_2718_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2718_, 0, v_fvarId_2708_);
lean_ctor_set(v___x_2718_, 1, v_binderName_2709_);
lean_ctor_set(v___x_2718_, 2, v___x_2690_);
lean_ctor_set(v___x_2718_, 3, v___x_2717_);
v___x_2719_ = lean_st_ref_take(v___y_2665_);
v_lctx_2720_ = lean_ctor_get(v___x_2719_, 0);
v_nextIdx_2721_ = lean_ctor_get(v___x_2719_, 1);
v_isSharedCheck_2740_ = !lean_is_exclusive(v___x_2719_);
if (v_isSharedCheck_2740_ == 0)
{
v___x_2723_ = v___x_2719_;
v_isShared_2724_ = v_isSharedCheck_2740_;
goto v_resetjp_2722_;
}
else
{
lean_inc(v_nextIdx_2721_);
lean_inc(v_lctx_2720_);
lean_dec(v___x_2719_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2740_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
lean_object* v___x_2725_; lean_object* v___x_2727_; 
lean_inc_ref(v___x_2718_);
v___x_2725_ = l_Lean_Compiler_LCNF_LCtx_addLetDecl(v___x_2687_, v_lctx_2720_, v___x_2718_);
if (v_isShared_2724_ == 0)
{
lean_ctor_set(v___x_2723_, 0, v___x_2725_);
v___x_2727_ = v___x_2723_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v___x_2725_);
lean_ctor_set(v_reuseFailAlloc_2739_, 1, v_nextIdx_2721_);
v___x_2727_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
lean_object* v___x_2728_; lean_object* v___y_2729_; uint8_t v___y_2730_; 
v___x_2728_ = lean_st_ref_put(v___y_2665_, v___x_2727_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2683_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v___y_2729_ = _res.v0;
v___y_2730_ = _res.v1;
}
if (v___y_2730_ == 0)
{
lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2736_; 
v___x_2731_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__10));
v___x_2732_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__2));
v___x_2733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2718_);
lean_ctor_set(v___x_2733_, 1, v___y_2729_);
v___x_2734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2734_, 0, v___y_2706_);
lean_ctor_set(v___x_2734_, 1, v___x_2733_);
if (v_isShared_2686_ == 0)
{
lean_ctor_set(v___x_2685_, 2, v___x_2734_);
lean_ctor_set(v___x_2685_, 1, v___x_2732_);
lean_ctor_set(v___x_2685_, 0, v___x_2731_);
v___x_2736_ = v___x_2685_;
goto v_reusejp_2735_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v___x_2731_);
lean_ctor_set(v_reuseFailAlloc_2737_, 1, v___x_2732_);
lean_ctor_set(v_reuseFailAlloc_2737_, 2, v___x_2734_);
v___x_2736_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2735_;
}
v_reusejp_2735_:
{
v_a_2675_ = v___x_2736_;
goto v___jp_2674_;
}
}
else
{
uint8_t v_tag_2738_; 
lean_dec_ref_known(v___x_2718_, 4);
lean_dec(v___y_2706_);
lean_del_object(v___x_2685_);
lean_dec_ref(v_bs_x27_2673_);
lean_dec(v___x_2659_);
v_tag_2738_ = 1;
struct lean_results_1 _res = {v___y_2729_, v_tag_2738_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2741_; 
lean_dec(v___x_2703_);
lean_del_object(v___x_2685_);
lean_dec_ref(v_code_2683_);
lean_dec_ref(v_bs_x27_2673_);
lean_dec(v___x_2659_);
v_tag_2741_ = 1;
struct lean_results_1 _res = {v___y_2706_, v_tag_2741_};
return _res;
}
}
}
else
{
uint8_t v_tag_2742_; 
lean_del_object(v___x_2685_);
lean_dec_ref(v_code_2683_);
lean_dec_ref(v_params_2682_);
lean_dec(v_ctorName_2681_);
lean_dec_ref(v_bs_x27_2673_);
lean_dec(v___x_2659_);
v_tag_2742_ = 1;
struct lean_results_1 _res = {v___y_2691_, v_tag_2742_};
return _res;
}
}
}
else
{
lean_object* v_code_2744_; lean_object* v___y_2745_; uint8_t v___y_2746_; 
v_code_2744_ = lean_ctor_get(v_v_2671_, 0);
lean_inc_ref(v_code_2744_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_2744_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v___y_2745_ = _res.v0;
v___y_2746_ = _res.v1;
}
if (v___y_2746_ == 0)
{
lean_object* v___x_2747_; 
v___x_2747_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_v_2671_, v___y_2745_);
v_a_2675_ = v___x_2747_;
goto v___jp_2674_;
}
else
{
uint8_t v_tag_2748_; 
lean_dec_ref_known(v_v_2671_, 1);
lean_dec_ref(v_bs_x27_2673_);
lean_dec(v___x_2659_);
v_tag_2748_ = 1;
struct lean_results_1 _res = {v___y_2745_, v_tag_2748_};
return _res;
}
}
v___jp_2674_:
{
size_t v___x_2676_; size_t v___x_2677_; lean_object* v___x_2678_; 
v___x_2676_ = ((size_t)1ULL);
v___x_2677_ = lean_usize_add(v_i_2661_, v___x_2676_);
v___x_2678_ = lean_array_uset(v_bs_x27_2673_, v_i_2661_, v_a_2675_);
v_i_2661_ = v___x_2677_;
v_bs_2662_ = v___x_2678_;
goto _start;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesNatToMono___redArg(lean_object* v_c_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_){
_start:
{
lean_object* v_resultType_2756_; lean_object* v_discr_2757_; lean_object* v_alts_2758_; lean_object* v___x_2760_; uint8_t v_isShared_2761_; uint8_t v_isSharedCheck_2801_; 
v_resultType_2756_ = lean_ctor_get(v_c_2749_, 1);
v_discr_2757_ = lean_ctor_get(v_c_2749_, 2);
v_alts_2758_ = lean_ctor_get(v_c_2749_, 3);
v_isSharedCheck_2801_ = !lean_is_exclusive(v_c_2749_);
if (v_isSharedCheck_2801_ == 0)
{
lean_object* v_unused_2802_; 
v_unused_2802_ = lean_ctor_get(v_c_2749_, 0);
lean_dec(v_unused_2802_);
v___x_2760_ = v_c_2749_;
v_isShared_2761_ = v_isSharedCheck_2801_;
goto v_resetjp_2759_;
}
else
{
lean_inc(v_alts_2758_);
lean_inc(v_discr_2757_);
lean_inc(v_resultType_2756_);
lean_dec(v_c_2749_);
v___x_2760_ = lean_box(0);
v_isShared_2761_ = v_isSharedCheck_2801_;
goto v_resetjp_2759_;
}
v_resetjp_2759_:
{
uint8_t v___x_2762_; lean_object* v___y_2763_; uint8_t v___y_2764_; 
v___x_2762_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_resultType_2756_, v_a_2753_, v_a_2754_);
v___y_2763_ = _res.v0;
v___y_2764_ = _res.v1;
}
lean_dec_ref(v_resultType_2756_);
if (v___y_2764_ == 0)
{
lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___y_2769_; uint8_t v___y_2770_; 
v___x_2765_ = lean_box(0);
v___x_2766_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1, &l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__1);
v___x_2767_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__2));
v___x_2768_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__15));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2762_, v___x_2767_, v___x_2766_, v___x_2768_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_);
v___y_2769_ = _res.v0;
v___y_2770_ = _res.v1;
}
if (v___y_2770_ == 0)
{
lean_object* v_fvarId_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___y_2783_; uint8_t v___y_2784_; 
v_fvarId_2771_ = lean_ctor_get(v___y_2769_, 0);
v___x_2772_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__4));
v___x_2773_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__6));
v___x_2774_ = lean_obj_once(&l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__7, &l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__7_once, _init_l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__7);
v___x_2775_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__9));
v___x_2776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2776_, 0, v_discr_2757_);
lean_inc(v_fvarId_2771_);
v___x_2777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2777_, 0, v_fvarId_2771_);
v___x_2778_ = lean_unsigned_to_nat(2u);
v___x_2779_ = lean_mk_empty_array_with_capacity(v___x_2778_);
lean_inc_ref(v___x_2776_);
v___x_2780_ = lean_array_push(v___x_2779_, v___x_2776_);
v___x_2781_ = lean_array_push(v___x_2780_, v___x_2777_);
v___x_2782_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2782_, 0, v___x_2775_);
lean_ctor_set(v___x_2782_, 1, v___x_2765_);
lean_ctor_set(v___x_2782_, 2, v___x_2781_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkLetDecl(v___x_2762_, v___x_2772_, v___x_2774_, v___x_2782_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_);
v___y_2783_ = _res.v0;
v___y_2784_ = _res.v1;
}
if (v___y_2784_ == 0)
{
size_t v_sz_2785_; size_t v___x_2786_; lean_object* v___y_2787_; uint8_t v___y_2788_; 
v_sz_2785_ = lean_array_size(v_alts_2758_);
v___x_2786_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20(v___x_2776_, v_sz_2785_, v___x_2786_, v_alts_2758_, v_a_2750_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_);
v___y_2787_ = _res.v0;
v___y_2788_ = _res.v1;
}
if (v___y_2788_ == 0)
{
lean_object* v_fvarId_2789_; lean_object* v___x_2791_; 
v_fvarId_2789_ = lean_ctor_get(v___y_2783_, 0);
lean_inc(v_fvarId_2789_);
if (v_isShared_2761_ == 0)
{
lean_ctor_set(v___x_2760_, 3, v___y_2787_);
lean_ctor_set(v___x_2760_, 2, v_fvarId_2789_);
lean_ctor_set(v___x_2760_, 1, v___y_2763_);
lean_ctor_set(v___x_2760_, 0, v___x_2773_);
v___x_2791_ = v___x_2760_;
goto v_reusejp_2790_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v___x_2773_);
lean_ctor_set(v_reuseFailAlloc_2796_, 1, v___y_2763_);
lean_ctor_set(v_reuseFailAlloc_2796_, 2, v_fvarId_2789_);
lean_ctor_set(v_reuseFailAlloc_2796_, 3, v___y_2787_);
v___x_2791_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2790_;
}
v_reusejp_2790_:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; uint8_t v_tag_2795_; 
v___x_2792_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2792_, 0, v___x_2791_);
v___x_2793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2793_, 0, v___y_2783_);
lean_ctor_set(v___x_2793_, 1, v___x_2792_);
v___x_2794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2794_, 0, v___y_2769_);
lean_ctor_set(v___x_2794_, 1, v___x_2793_);
v_tag_2795_ = 0;
struct lean_results_1 _res = {v___x_2794_, v_tag_2795_};
return _res;
}
}
else
{
uint8_t v_tag_2797_; 
lean_dec(v___y_2783_);
lean_dec(v___y_2769_);
lean_dec(v___y_2763_);
lean_del_object(v___x_2760_);
v_tag_2797_ = 1;
struct lean_results_1 _res = {v___y_2787_, v_tag_2797_};
return _res;
}
}
else
{
uint8_t v_tag_2798_; 
lean_dec_ref_known(v___x_2776_, 1);
lean_dec(v___y_2769_);
lean_dec(v___y_2763_);
lean_del_object(v___x_2760_);
lean_dec_ref(v_alts_2758_);
v_tag_2798_ = 1;
struct lean_results_1 _res = {v___y_2783_, v_tag_2798_};
return _res;
}
}
else
{
uint8_t v_tag_2799_; 
lean_dec(v___y_2763_);
lean_del_object(v___x_2760_);
lean_dec_ref(v_alts_2758_);
lean_dec(v_discr_2757_);
v_tag_2799_ = 1;
struct lean_results_1 _res = {v___y_2769_, v_tag_2799_};
return _res;
}
}
else
{
uint8_t v_tag_2800_; 
lean_del_object(v___x_2760_);
lean_dec_ref(v_alts_2758_);
lean_dec(v_discr_2757_);
v_tag_2800_ = 1;
struct lean_results_1 _res = {v___y_2763_, v_tag_2800_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_toMono(lean_object* v_code_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_, lean_object* v_a_2808_){
_start:
{
lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v_decl_2820_; lean_object* v_k_2821_; lean_object* v___y_2822_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2826_; 
switch(lean_ptr_tag(v_code_2803_))
{
case 0:
{
lean_object* v_decl_2893_; lean_object* v_k_2894_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v_value_2933_; 
v_decl_2893_ = lean_ctor_get(v_code_2803_, 0);
v_k_2894_ = lean_ctor_get(v_code_2803_, 1);
v_value_2933_ = lean_ctor_get(v_decl_2893_, 3);
lean_inc(v_value_2933_);
if (lean_obj_tag(v_value_2933_) == 3)
{
lean_object* v_declName_2934_; 
v_declName_2934_ = lean_ctor_get(v_value_2933_, 0);
lean_inc(v_declName_2934_);
if (lean_obj_tag(v_declName_2934_) == 1)
{
lean_object* v_pre_2935_; 
v_pre_2935_ = lean_ctor_get(v_declName_2934_, 0);
lean_inc(v_pre_2935_);
if (lean_obj_tag(v_pre_2935_) == 1)
{
lean_object* v_pre_2936_; 
v_pre_2936_ = lean_ctor_get(v_pre_2935_, 0);
if (lean_obj_tag(v_pre_2936_) == 0)
{
lean_object* v_type_2937_; lean_object* v_args_2938_; lean_object* v___x_2940_; uint8_t v_isShared_2941_; uint8_t v_isSharedCheck_2989_; 
v_type_2937_ = lean_ctor_get(v_decl_2893_, 2);
v_args_2938_ = lean_ctor_get(v_value_2933_, 2);
v_isSharedCheck_2989_ = !lean_is_exclusive(v_value_2933_);
if (v_isSharedCheck_2989_ == 0)
{
lean_object* v_unused_2990_; lean_object* v_unused_2991_; 
v_unused_2990_ = lean_ctor_get(v_value_2933_, 1);
lean_dec(v_unused_2990_);
v_unused_2991_ = lean_ctor_get(v_value_2933_, 0);
lean_dec(v_unused_2991_);
v___x_2940_ = v_value_2933_;
v_isShared_2941_ = v_isSharedCheck_2989_;
goto v_resetjp_2939_;
}
else
{
lean_inc(v_args_2938_);
lean_dec(v_value_2933_);
v___x_2940_ = lean_box(0);
v_isShared_2941_ = v_isSharedCheck_2989_;
goto v_resetjp_2939_;
}
v_resetjp_2939_:
{
lean_object* v_str_2942_; lean_object* v_str_2943_; lean_object* v___x_2944_; uint8_t v___x_2945_; 
v_str_2942_ = lean_ctor_get(v_declName_2934_, 1);
lean_inc_ref(v_str_2942_);
lean_dec_ref_known(v_declName_2934_, 2);
v_str_2943_ = lean_ctor_get(v_pre_2935_, 1);
lean_inc_ref(v_str_2943_);
lean_dec_ref_known(v_pre_2935_, 2);
v___x_2944_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__5));
v___x_2945_ = lean_string_dec_eq(v_str_2943_, v___x_2944_);
lean_dec_ref(v_str_2943_);
if (v___x_2945_ == 0)
{
lean_dec_ref(v_str_2942_);
lean_del_object(v___x_2940_);
lean_dec_ref(v_args_2938_);
v___y_2896_ = v_a_2804_;
v___y_2897_ = v_a_2805_;
v___y_2898_ = v_a_2806_;
v___y_2899_ = v_a_2807_;
v___y_2900_ = v_a_2808_;
goto v___jp_2895_;
}
else
{
lean_object* v___x_2946_; uint8_t v___x_2947_; 
v___x_2946_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_toMono___closed__8));
v___x_2947_ = lean_string_dec_eq(v_str_2942_, v___x_2946_);
lean_dec_ref(v_str_2942_);
if (v___x_2947_ == 0)
{
lean_del_object(v___x_2940_);
lean_dec_ref(v_args_2938_);
v___y_2896_ = v_a_2804_;
v___y_2897_ = v_a_2805_;
v___y_2898_ = v_a_2806_;
v___y_2899_ = v_a_2807_;
v___y_2900_ = v_a_2808_;
goto v___jp_2895_;
}
else
{
lean_object* v___x_2949_; uint8_t v_isShared_2950_; uint8_t v_isSharedCheck_2986_; 
lean_inc_ref(v_type_2937_);
lean_inc_ref(v_k_2894_);
lean_inc_ref(v_decl_2893_);
v_isSharedCheck_2986_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_2986_ == 0)
{
lean_object* v_unused_2987_; lean_object* v_unused_2988_; 
v_unused_2987_ = lean_ctor_get(v_code_2803_, 1);
lean_dec(v_unused_2987_);
v_unused_2988_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_2988_);
v___x_2949_ = v_code_2803_;
v_isShared_2950_ = v_isSharedCheck_2986_;
goto v_resetjp_2948_;
}
else
{
lean_dec(v_code_2803_);
v___x_2949_ = lean_box(0);
v_isShared_2950_ = v_isSharedCheck_2986_;
goto v_resetjp_2948_;
}
v_resetjp_2948_:
{
lean_object* v___x_2951_; lean_object* v___x_2952_; uint8_t v___x_2953_; 
v___x_2951_ = lean_array_get_size(v_args_2938_);
v___x_2952_ = lean_unsigned_to_nat(1u);
v___x_2953_ = lean_nat_dec_eq(v___x_2951_, v___x_2952_);
if (v___x_2953_ == 0)
{
lean_object* v___x_2954_; 
lean_del_object(v___x_2949_);
lean_del_object(v___x_2940_);
lean_dec_ref(v_args_2938_);
lean_dec_ref(v_type_2937_);
lean_dec_ref(v_k_2894_);
lean_dec_ref(v_decl_2893_);
v___x_2954_ = lean_obj_once(&l_Lean_Compiler_LCNF_Code_toMono___closed__5, &l_Lean_Compiler_LCNF_Code_toMono___closed__5_once, _init_l_Lean_Compiler_LCNF_Code_toMono___closed__5);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2954_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
else
{
lean_object* v___x_2957_; lean_object* v___x_2958_; uint8_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___y_2962_; uint8_t v___y_2963_; 
v___x_2957_ = lean_unsigned_to_nat(0u);
v___x_2958_ = lean_array_fget(v_args_2938_, v___x_2957_);
lean_dec_ref(v_args_2938_);
v___x_2959_ = 0;
v___x_2960_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___closed__6));
v___x_2961_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesThunkToMono___redArg___closed__5));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_2959_, v___x_2960_, v___x_2961_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
v___y_2962_ = _res.v0;
v___y_2963_ = _res.v1;
}
if (v___y_2963_ == 0)
{
lean_object* v_fvarId_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2973_; 
v_fvarId_2964_ = lean_ctor_get(v___y_2962_, 0);
v___x_2965_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__7));
v___x_2966_ = lean_box(0);
lean_inc(v_fvarId_2964_);
v___x_2967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2967_, 0, v_fvarId_2964_);
v___x_2968_ = lean_unsigned_to_nat(2u);
v___x_2969_ = lean_mk_empty_array_with_capacity(v___x_2968_);
v___x_2970_ = lean_array_push(v___x_2969_, v___x_2958_);
v___x_2971_ = lean_array_push(v___x_2970_, v___x_2967_);
if (v_isShared_2941_ == 0)
{
lean_ctor_set(v___x_2940_, 2, v___x_2971_);
lean_ctor_set(v___x_2940_, 1, v___x_2966_);
lean_ctor_set(v___x_2940_, 0, v___x_2965_);
v___x_2973_ = v___x_2940_;
goto v_reusejp_2972_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v___x_2965_);
lean_ctor_set(v_reuseFailAlloc_2984_, 1, v___x_2966_);
lean_ctor_set(v_reuseFailAlloc_2984_, 2, v___x_2971_);
v___x_2973_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2972_;
}
v_reusejp_2972_:
{
lean_object* v___y_2974_; uint8_t v___y_2975_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateLetDeclImp___redArg(v___x_2959_, v_decl_2893_, v_type_2937_, v___x_2973_, v_a_2806_);
v___y_2974_ = _res.v0;
v___y_2975_ = _res.v1;
}
if (v___y_2975_ == 0)
{
lean_object* v___y_2976_; uint8_t v___y_2977_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_k_2894_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
if (v___y_2977_ == 0)
{
lean_object* v___x_2979_; 
if (v_isShared_2950_ == 0)
{
lean_ctor_set(v___x_2949_, 1, v___y_2976_);
lean_ctor_set(v___x_2949_, 0, v___y_2974_);
v___x_2979_ = v___x_2949_;
goto v_reusejp_2978_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v___y_2974_);
lean_ctor_set(v_reuseFailAlloc_2982_, 1, v___y_2976_);
v___x_2979_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2978_;
}
v_reusejp_2978_:
{
lean_object* v___x_2980_; uint8_t v_tag_2981_; 
v___x_2980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2980_, 0, v___y_2962_);
lean_ctor_set(v___x_2980_, 1, v___x_2979_);
v_tag_2981_ = 0;
struct lean_results_1 _res = {v___x_2980_, v_tag_2981_};
return _res;
}
}
else
{
lean_dec(v___y_2974_);
lean_dec(v___y_2962_);
lean_del_object(v___x_2949_);
struct lean_results_1 _res = {v___y_2976_, v___y_2977_};
return _res;
}
}
else
{
uint8_t v_tag_2983_; 
lean_dec(v___y_2962_);
lean_del_object(v___x_2949_);
lean_dec_ref(v_k_2894_);
v_tag_2983_ = 1;
struct lean_results_1 _res = {v___y_2974_, v_tag_2983_};
return _res;
}
}
}
else
{
uint8_t v_tag_2985_; 
lean_dec(v___x_2958_);
lean_del_object(v___x_2949_);
lean_del_object(v___x_2940_);
lean_dec_ref(v_type_2937_);
lean_dec_ref(v_k_2894_);
lean_dec_ref(v_decl_2893_);
v_tag_2985_ = 1;
struct lean_results_1 _res = {v___y_2962_, v_tag_2985_};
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
lean_dec_ref_known(v_pre_2935_, 2);
lean_dec_ref_known(v_declName_2934_, 2);
lean_dec_ref_known(v_value_2933_, 3);
v___y_2896_ = v_a_2804_;
v___y_2897_ = v_a_2805_;
v___y_2898_ = v_a_2806_;
v___y_2899_ = v_a_2807_;
v___y_2900_ = v_a_2808_;
goto v___jp_2895_;
}
}
else
{
lean_dec(v_pre_2935_);
lean_dec_ref_known(v_declName_2934_, 2);
lean_dec_ref_known(v_value_2933_, 3);
v___y_2896_ = v_a_2804_;
v___y_2897_ = v_a_2805_;
v___y_2898_ = v_a_2806_;
v___y_2899_ = v_a_2807_;
v___y_2900_ = v_a_2808_;
goto v___jp_2895_;
}
}
else
{
lean_dec_ref_known(v_value_2933_, 3);
lean_dec(v_declName_2934_);
v___y_2896_ = v_a_2804_;
v___y_2897_ = v_a_2805_;
v___y_2898_ = v_a_2806_;
v___y_2899_ = v_a_2807_;
v___y_2900_ = v_a_2808_;
goto v___jp_2895_;
}
}
else
{
lean_dec(v_value_2933_);
v___y_2896_ = v_a_2804_;
v___y_2897_ = v_a_2805_;
v___y_2898_ = v_a_2806_;
v___y_2899_ = v_a_2807_;
v___y_2900_ = v_a_2808_;
goto v___jp_2895_;
}
v___jp_2895_:
{
lean_object* v___y_2901_; uint8_t v___y_2902_; 
lean_inc_ref(v_decl_2893_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_toMono(v_decl_2893_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
v___y_2901_ = _res.v0;
v___y_2902_ = _res.v1;
}
if (v___y_2902_ == 0)
{
lean_object* v___y_2903_; uint8_t v___y_2904_; 
lean_inc_ref(v_k_2894_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_k_2894_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
v___y_2903_ = _res.v0;
v___y_2904_ = _res.v1;
}
if (v___y_2904_ == 0)
{
size_t v___x_2905_; size_t v___x_2906_; uint8_t v___x_2907_; 
v___x_2905_ = lean_ptr_addr(v_k_2894_);
v___x_2906_ = lean_ptr_addr(v___y_2903_);
v___x_2907_ = lean_usize_dec_eq(v___x_2905_, v___x_2906_);
if (v___x_2907_ == 0)
{
lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2915_; 
v_isSharedCheck_2915_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_2915_ == 0)
{
lean_object* v_unused_2916_; lean_object* v_unused_2917_; 
v_unused_2916_ = lean_ctor_get(v_code_2803_, 1);
lean_dec(v_unused_2916_);
v_unused_2917_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_2917_);
v___x_2909_ = v_code_2803_;
v_isShared_2910_ = v_isSharedCheck_2915_;
goto v_resetjp_2908_;
}
else
{
lean_dec(v_code_2803_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2915_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___x_2912_; 
if (v_isShared_2910_ == 0)
{
lean_ctor_set(v___x_2909_, 1, v___y_2903_);
lean_ctor_set(v___x_2909_, 0, v___y_2901_);
v___x_2912_ = v___x_2909_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2914_; 
v_reuseFailAlloc_2914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2914_, 0, v___y_2901_);
lean_ctor_set(v_reuseFailAlloc_2914_, 1, v___y_2903_);
v___x_2912_ = v_reuseFailAlloc_2914_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
uint8_t v_tag_2913_; 
v_tag_2913_ = 0;
struct lean_results_1 _res = {v___x_2912_, v_tag_2913_};
return _res;
}
}
}
else
{
size_t v___x_2918_; size_t v___x_2919_; uint8_t v___x_2920_; 
v___x_2918_ = lean_ptr_addr(v_decl_2893_);
v___x_2919_ = lean_ptr_addr(v___y_2901_);
v___x_2920_ = lean_usize_dec_eq(v___x_2918_, v___x_2919_);
if (v___x_2920_ == 0)
{
lean_object* v___x_2922_; uint8_t v_isShared_2923_; uint8_t v_isSharedCheck_2928_; 
v_isSharedCheck_2928_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_2928_ == 0)
{
lean_object* v_unused_2929_; lean_object* v_unused_2930_; 
v_unused_2929_ = lean_ctor_get(v_code_2803_, 1);
lean_dec(v_unused_2929_);
v_unused_2930_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_2930_);
v___x_2922_ = v_code_2803_;
v_isShared_2923_ = v_isSharedCheck_2928_;
goto v_resetjp_2921_;
}
else
{
lean_dec(v_code_2803_);
v___x_2922_ = lean_box(0);
v_isShared_2923_ = v_isSharedCheck_2928_;
goto v_resetjp_2921_;
}
v_resetjp_2921_:
{
lean_object* v___x_2925_; 
if (v_isShared_2923_ == 0)
{
lean_ctor_set(v___x_2922_, 1, v___y_2903_);
lean_ctor_set(v___x_2922_, 0, v___y_2901_);
v___x_2925_ = v___x_2922_;
goto v_reusejp_2924_;
}
else
{
lean_object* v_reuseFailAlloc_2927_; 
v_reuseFailAlloc_2927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2927_, 0, v___y_2901_);
lean_ctor_set(v_reuseFailAlloc_2927_, 1, v___y_2903_);
v___x_2925_ = v_reuseFailAlloc_2927_;
goto v_reusejp_2924_;
}
v_reusejp_2924_:
{
uint8_t v_tag_2926_; 
v_tag_2926_ = 0;
struct lean_results_1 _res = {v___x_2925_, v_tag_2926_};
return _res;
}
}
}
else
{
uint8_t v_tag_2931_; 
lean_dec(v___y_2903_);
lean_dec(v___y_2901_);
v_tag_2931_ = 0;
struct lean_results_1 _res = {v_code_2803_, v_tag_2931_};
return _res;
}
}
}
else
{
lean_dec(v___y_2901_);
lean_dec_ref_known(v_code_2803_, 2);
struct lean_results_1 _res = {v___y_2903_, v___y_2904_};
return _res;
}
}
else
{
uint8_t v_tag_2932_; 
lean_dec_ref_known(v_code_2803_, 2);
v_tag_2932_ = 1;
struct lean_results_1 _res = {v___y_2901_, v_tag_2932_};
return _res;
}
}
}
case 3:
{
lean_object* v_fvarId_2992_; lean_object* v_args_2993_; size_t v_sz_2994_; size_t v___x_2995_; lean_object* v___y_2996_; uint8_t v___y_2997_; 
v_fvarId_2992_ = lean_ctor_get(v_code_2803_, 0);
v_args_2993_ = lean_ctor_get(v_code_2803_, 1);
v_sz_2994_ = lean_array_size(v_args_2993_);
v___x_2995_ = ((size_t)0ULL);
lean_inc_ref(v_args_2993_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_ctorAppToMono_spec__1___redArg(v_sz_2994_, v___x_2995_, v_args_2993_, v_a_2804_);
v___y_2996_ = _res.v0;
v___y_2997_ = _res.v1;
}
if (v___y_2997_ == 0)
{
uint8_t v___x_2998_; 
v___x_2998_ = l_Lean_instBEqFVarId_beq(v_fvarId_2992_, v_fvarId_2992_);
if (v___x_2998_ == 0)
{
lean_object* v___x_3000_; uint8_t v_isShared_3001_; uint8_t v_isSharedCheck_3006_; 
lean_inc(v_fvarId_2992_);
v_isSharedCheck_3006_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_3006_ == 0)
{
lean_object* v_unused_3007_; lean_object* v_unused_3008_; 
v_unused_3007_ = lean_ctor_get(v_code_2803_, 1);
lean_dec(v_unused_3007_);
v_unused_3008_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_3008_);
v___x_3000_ = v_code_2803_;
v_isShared_3001_ = v_isSharedCheck_3006_;
goto v_resetjp_2999_;
}
else
{
lean_dec(v_code_2803_);
v___x_3000_ = lean_box(0);
v_isShared_3001_ = v_isSharedCheck_3006_;
goto v_resetjp_2999_;
}
v_resetjp_2999_:
{
lean_object* v___x_3003_; 
if (v_isShared_3001_ == 0)
{
lean_ctor_set(v___x_3000_, 1, v___y_2996_);
v___x_3003_ = v___x_3000_;
goto v_reusejp_3002_;
}
else
{
lean_object* v_reuseFailAlloc_3005_; 
v_reuseFailAlloc_3005_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3005_, 0, v_fvarId_2992_);
lean_ctor_set(v_reuseFailAlloc_3005_, 1, v___y_2996_);
v___x_3003_ = v_reuseFailAlloc_3005_;
goto v_reusejp_3002_;
}
v_reusejp_3002_:
{
uint8_t v_tag_3004_; 
v_tag_3004_ = 0;
struct lean_results_1 _res = {v___x_3003_, v_tag_3004_};
return _res;
}
}
}
else
{
size_t v___x_3009_; size_t v___x_3010_; uint8_t v___x_3011_; 
v___x_3009_ = lean_ptr_addr(v_args_2993_);
v___x_3010_ = lean_ptr_addr(v___y_2996_);
v___x_3011_ = lean_usize_dec_eq(v___x_3009_, v___x_3010_);
if (v___x_3011_ == 0)
{
lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3019_; 
lean_inc(v_fvarId_2992_);
v_isSharedCheck_3019_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_3019_ == 0)
{
lean_object* v_unused_3020_; lean_object* v_unused_3021_; 
v_unused_3020_ = lean_ctor_get(v_code_2803_, 1);
lean_dec(v_unused_3020_);
v_unused_3021_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_3021_);
v___x_3013_ = v_code_2803_;
v_isShared_3014_ = v_isSharedCheck_3019_;
goto v_resetjp_3012_;
}
else
{
lean_dec(v_code_2803_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3019_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
lean_object* v___x_3016_; 
if (v_isShared_3014_ == 0)
{
lean_ctor_set(v___x_3013_, 1, v___y_2996_);
v___x_3016_ = v___x_3013_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v_fvarId_2992_);
lean_ctor_set(v_reuseFailAlloc_3018_, 1, v___y_2996_);
v___x_3016_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
uint8_t v_tag_3017_; 
v_tag_3017_ = 0;
struct lean_results_1 _res = {v___x_3016_, v_tag_3017_};
return _res;
}
}
}
else
{
uint8_t v_tag_3022_; 
lean_dec(v___y_2996_);
v_tag_3022_ = 0;
struct lean_results_1 _res = {v_code_2803_, v_tag_3022_};
return _res;
}
}
}
else
{
uint8_t v_tag_3023_; 
lean_dec_ref_known(v_code_2803_, 2);
v_tag_3023_ = 1;
struct lean_results_1 _res = {v___y_2996_, v_tag_3023_};
return _res;
}
}
case 4:
{
lean_object* v_cases_3024_; lean_object* v_typeName_3025_; lean_object* v_resultType_3026_; lean_object* v_discr_3027_; lean_object* v_alts_3028_; lean_object* v___x_3029_; uint8_t v___x_3030_; 
v_cases_3024_ = lean_ctor_get(v_code_2803_, 0);
lean_inc_ref(v_cases_3024_);
v_typeName_3025_ = lean_ctor_get(v_cases_3024_, 0);
v_resultType_3026_ = lean_ctor_get(v_cases_3024_, 1);
v_discr_3027_ = lean_ctor_get(v_cases_3024_, 2);
v_alts_3028_ = lean_ctor_get(v_cases_3024_, 3);
v___x_3029_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesNatToMono___redArg___closed__0));
v___x_3030_ = lean_name_eq(v_typeName_3025_, v___x_3029_);
if (v___x_3030_ == 0)
{
lean_object* v___x_3031_; uint8_t v___x_3032_; 
v___x_3031_ = ((lean_object*)(l_Lean_Compiler_LCNF_casesIntToMono___redArg___closed__3));
v___x_3032_ = lean_name_eq(v_typeName_3025_, v___x_3031_);
if (v___x_3032_ == 0)
{
lean_object* v___x_3033_; uint8_t v___x_3034_; 
v___x_3033_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__9));
v___x_3034_ = lean_name_eq(v_typeName_3025_, v___x_3033_);
if (v___x_3034_ == 0)
{
lean_object* v___x_3035_; uint8_t v___x_3036_; 
v___x_3035_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__11));
v___x_3036_ = lean_name_eq(v_typeName_3025_, v___x_3035_);
if (v___x_3036_ == 0)
{
lean_object* v___x_3037_; uint8_t v___x_3038_; 
v___x_3037_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__13));
v___x_3038_ = lean_name_eq(v_typeName_3025_, v___x_3037_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; uint8_t v___x_3040_; 
v___x_3039_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__15));
v___x_3040_ = lean_name_eq(v_typeName_3025_, v___x_3039_);
if (v___x_3040_ == 0)
{
lean_object* v___x_3041_; uint8_t v___x_3042_; 
v___x_3041_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__17));
v___x_3042_ = lean_name_eq(v_typeName_3025_, v___x_3041_);
if (v___x_3042_ == 0)
{
lean_object* v___x_3043_; uint8_t v___x_3044_; 
v___x_3043_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__18));
v___x_3044_ = lean_name_eq(v_typeName_3025_, v___x_3043_);
if (v___x_3044_ == 0)
{
lean_object* v___x_3045_; uint8_t v___x_3046_; 
v___x_3045_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__19));
v___x_3046_ = lean_name_eq(v_typeName_3025_, v___x_3045_);
if (v___x_3046_ == 0)
{
lean_object* v___x_3047_; uint8_t v___x_3048_; 
v___x_3047_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__20));
v___x_3048_ = lean_name_eq(v_typeName_3025_, v___x_3047_);
if (v___x_3048_ == 0)
{
lean_object* v___x_3049_; uint8_t v___x_3050_; 
v___x_3049_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__21));
v___x_3050_ = lean_name_eq(v_typeName_3025_, v___x_3049_);
if (v___x_3050_ == 0)
{
lean_object* v___x_3051_; uint8_t v___x_3052_; 
v___x_3051_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__22));
v___x_3052_ = lean_name_eq(v_typeName_3025_, v___x_3051_);
if (v___x_3052_ == 0)
{
lean_object* v___x_3053_; uint8_t v___x_3054_; 
v___x_3053_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__23));
v___x_3054_ = lean_name_eq(v_typeName_3025_, v___x_3053_);
if (v___x_3054_ == 0)
{
lean_object* v___x_3055_; uint8_t v___x_3056_; 
v___x_3055_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__24));
v___x_3056_ = lean_name_eq(v_typeName_3025_, v___x_3055_);
if (v___x_3056_ == 0)
{
lean_object* v___x_3057_; uint8_t v___x_3058_; 
v___x_3057_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_toMono___closed__25));
v___x_3058_ = lean_name_eq(v_typeName_3025_, v___x_3057_);
if (v___x_3058_ == 0)
{
lean_object* v___y_3059_; uint8_t v___y_3060_; 
lean_inc(v_typeName_3025_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_hasTrivialStructure_x3f(v_typeName_3025_, v_a_2807_, v_a_2808_);
v___y_3059_ = _res.v0;
v___y_3060_ = _res.v1;
}
if (v___y_3060_ == 0)
{
if (lean_obj_tag(v___y_3059_) == 1)
{
lean_object* v_val_3061_; lean_object* v___y_3062_; uint8_t v___y_3063_; 
lean_dec_ref_known(v_code_2803_, 1);
v_val_3061_ = lean_ctor_get(v___y_3059_, 0);
lean_inc(v_val_3061_);
lean_dec_ref_known(v___y_3059_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_trivialStructToMono(v_val_3061_, v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
v___y_3062_ = _res.v0;
v___y_3063_ = _res.v1;
}
lean_dec(v_val_3061_);
struct lean_results_1 _res = {v___y_3062_, v___y_3063_};
return _res;
}
else
{
lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3123_; 
lean_inc_ref(v_alts_3028_);
lean_inc(v_discr_3027_);
lean_inc_ref(v_resultType_3026_);
lean_inc(v_typeName_3025_);
lean_dec(v___y_3059_);
v_isSharedCheck_3123_ = !lean_is_exclusive(v_cases_3024_);
if (v_isSharedCheck_3123_ == 0)
{
lean_object* v_unused_3124_; lean_object* v_unused_3125_; lean_object* v_unused_3126_; lean_object* v_unused_3127_; 
v_unused_3124_ = lean_ctor_get(v_cases_3024_, 3);
lean_dec(v_unused_3124_);
v_unused_3125_ = lean_ctor_get(v_cases_3024_, 2);
lean_dec(v_unused_3125_);
v_unused_3126_ = lean_ctor_get(v_cases_3024_, 1);
lean_dec(v_unused_3126_);
v_unused_3127_ = lean_ctor_get(v_cases_3024_, 0);
lean_dec(v_unused_3127_);
v___x_3065_ = v_cases_3024_;
v_isShared_3066_ = v_isSharedCheck_3123_;
goto v_resetjp_3064_;
}
else
{
lean_dec(v_cases_3024_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3123_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v___y_3067_; uint8_t v___y_3068_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_resultType_3026_, v_a_2807_, v_a_2808_);
v___y_3067_ = _res.v0;
v___y_3068_ = _res.v1;
}
if (v___y_3068_ == 0)
{
lean_object* v___x_3069_; lean_object* v_env_3070_; lean_object* v___x_3071_; 
v___x_3069_ = lean_st_ref_get(v_a_2808_);
v_env_3070_ = lean_ctor_get(v___x_3069_, 0);
lean_inc_ref(v_env_3070_);
lean_dec(v___x_3069_);
v___x_3071_ = l_Lean_Environment_find_x3f(v_env_3070_, v_typeName_3025_, v___x_3058_);
if (lean_obj_tag(v___x_3071_) == 1)
{
lean_object* v_val_3072_; 
v_val_3072_ = lean_ctor_get(v___x_3071_, 0);
lean_inc(v_val_3072_);
lean_dec_ref_known(v___x_3071_, 1);
if (lean_obj_tag(v_val_3072_) == 5)
{
lean_object* v_val_3073_; lean_object* v___x_3075_; uint8_t v_isShared_3076_; uint8_t v_isSharedCheck_3121_; 
v_val_3073_ = lean_ctor_get(v_val_3072_, 0);
v_isSharedCheck_3121_ = !lean_is_exclusive(v_val_3072_);
if (v_isSharedCheck_3121_ == 0)
{
v___x_3075_ = v_val_3072_;
v_isShared_3076_ = v_isSharedCheck_3121_;
goto v_resetjp_3074_;
}
else
{
lean_inc(v_val_3073_);
lean_dec(v_val_3072_);
v___x_3075_ = lean_box(0);
v_isShared_3076_ = v_isSharedCheck_3121_;
goto v_resetjp_3074_;
}
v_resetjp_3074_:
{
lean_object* v_toConstantVal_3077_; lean_object* v_name_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; 
v_toConstantVal_3077_ = lean_ctor_get(v_val_3073_, 0);
lean_inc_ref(v_toConstantVal_3077_);
lean_dec_ref(v_val_3073_);
v_name_3078_ = lean_ctor_get(v_toConstantVal_3077_, 0);
lean_inc(v_name_3078_);
lean_dec_ref(v_toConstantVal_3077_);
v___x_3079_ = l_Lean_mkCasesOnName(v_name_3078_);
v___x_3080_ = l_Lean_Compiler_getImplementedBy_x3f(v_env_3070_, v___x_3079_);
if (!lean_is_scalar(v___x_3080_))
{
lean_object* v___x_3103_; uint8_t v_isShared_3104_; uint8_t v_isSharedCheck_3119_; 
lean_dec_ref_known(v___x_3080_, 1);
lean_del_object(v___x_3075_);
lean_dec_ref(v_resultType_3026_);
v_isSharedCheck_3119_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_3119_ == 0)
{
lean_object* v_unused_3120_; 
v_unused_3120_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_3120_);
v___x_3103_ = v_code_2803_;
v_isShared_3104_ = v_isSharedCheck_3119_;
goto v_resetjp_3102_;
}
else
{
lean_dec(v_code_2803_);
v___x_3103_ = lean_box(0);
v_isShared_3104_ = v_isSharedCheck_3119_;
goto v_resetjp_3102_;
}
v_resetjp_3102_:
{
lean_object* v___x_3105_; lean_object* v___x_3106_; size_t v_sz_3107_; size_t v___x_3108_; lean_object* v___y_3109_; uint8_t v___y_3110_; 
v___x_3105_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___closed__4));
v___x_3106_ = l_Lean_Name_append(v_typeName_3025_, v___x_3105_);
v_sz_3107_ = lean_array_size(v_alts_3028_);
v___x_3108_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6(v_env_3070_, v___x_3058_, v_sz_3107_, v___x_3108_, v_alts_3028_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
v___y_3109_ = _res.v0;
v___y_3110_ = _res.v1;
}
lean_dec_ref(v_env_3070_);
if (v___y_3110_ == 0)
{
lean_object* v___x_3112_; 
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 3, v___y_3109_);
lean_ctor_set(v___x_3065_, 1, v___y_3067_);
lean_ctor_set(v___x_3065_, 0, v___x_3106_);
v___x_3112_ = v___x_3065_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3117_; 
v_reuseFailAlloc_3117_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3117_, 0, v___x_3106_);
lean_ctor_set(v_reuseFailAlloc_3117_, 1, v___y_3067_);
lean_ctor_set(v_reuseFailAlloc_3117_, 2, v_discr_3027_);
lean_ctor_set(v_reuseFailAlloc_3117_, 3, v___y_3109_);
v___x_3112_ = v_reuseFailAlloc_3117_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
lean_object* v___x_3114_; 
if (v_isShared_3104_ == 0)
{
lean_ctor_set(v___x_3103_, 0, v___x_3112_);
v___x_3114_ = v___x_3103_;
goto v_reusejp_3113_;
}
else
{
lean_object* v_reuseFailAlloc_3116_; 
v_reuseFailAlloc_3116_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3116_, 0, v___x_3112_);
v___x_3114_ = v_reuseFailAlloc_3116_;
goto v_reusejp_3113_;
}
v_reusejp_3113_:
{
uint8_t v_tag_3115_; 
v_tag_3115_ = 0;
struct lean_results_1 _res = {v___x_3114_, v_tag_3115_};
return _res;
}
}
}
else
{
uint8_t v_tag_3118_; 
lean_dec(v___x_3106_);
lean_del_object(v___x_3103_);
lean_dec(v___y_3067_);
lean_del_object(v___x_3065_);
lean_dec(v_discr_3027_);
v_tag_3118_ = 1;
struct lean_results_1 _res = {v___y_3109_, v_tag_3118_};
return _res;
}
}
}
else
{
size_t v_sz_3081_; size_t v___x_3082_; lean_object* v___y_3083_; uint8_t v___y_3084_; 
lean_dec_ref(v_env_3070_);
v_sz_3081_ = lean_array_size(v_alts_3028_);
v___x_3082_ = ((size_t)0ULL);
lean_inc_ref(v_alts_3028_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__4(v_sz_3081_, v___x_3082_, v_alts_3028_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
v___y_3083_ = _res.v0;
v___y_3084_ = _res.v1;
}
if (v___y_3084_ == 0)
{
size_t v___x_3093_; size_t v___x_3094_; uint8_t v___x_3095_; 
v___x_3093_ = lean_ptr_addr(v_alts_3028_);
lean_dec_ref(v_alts_3028_);
v___x_3094_ = lean_ptr_addr(v___y_3083_);
v___x_3095_ = lean_usize_dec_eq(v___x_3093_, v___x_3094_);
if (v___x_3095_ == 0)
{
lean_dec_ref(v_resultType_3026_);
lean_dec_ref_known(v_code_2803_, 1);
goto v___jp_3085_;
}
else
{
size_t v___x_3096_; size_t v___x_3097_; uint8_t v___x_3098_; 
v___x_3096_ = lean_ptr_addr(v_resultType_3026_);
lean_dec_ref(v_resultType_3026_);
v___x_3097_ = lean_ptr_addr(v___y_3067_);
v___x_3098_ = lean_usize_dec_eq(v___x_3096_, v___x_3097_);
if (v___x_3098_ == 0)
{
lean_dec_ref_known(v_code_2803_, 1);
goto v___jp_3085_;
}
else
{
uint8_t v___x_3099_; 
v___x_3099_ = l_Lean_instBEqFVarId_beq(v_discr_3027_, v_discr_3027_);
if (v___x_3099_ == 0)
{
lean_dec_ref_known(v_code_2803_, 1);
goto v___jp_3085_;
}
else
{
uint8_t v_tag_3100_; 
lean_dec(v___y_3083_);
lean_del_object(v___x_3075_);
lean_dec(v___y_3067_);
lean_del_object(v___x_3065_);
lean_dec(v_discr_3027_);
lean_dec(v_typeName_3025_);
v_tag_3100_ = 0;
struct lean_results_1 _res = {v_code_2803_, v_tag_3100_};
return _res;
}
}
}
v___jp_3085_:
{
lean_object* v___x_3087_; 
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 3, v___y_3083_);
lean_ctor_set(v___x_3065_, 1, v___y_3067_);
v___x_3087_ = v___x_3065_;
goto v_reusejp_3086_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v_typeName_3025_);
lean_ctor_set(v_reuseFailAlloc_3092_, 1, v___y_3067_);
lean_ctor_set(v_reuseFailAlloc_3092_, 2, v_discr_3027_);
lean_ctor_set(v_reuseFailAlloc_3092_, 3, v___y_3083_);
v___x_3087_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3086_;
}
v_reusejp_3086_:
{
lean_object* v___x_3089_; 
if (v_isShared_3076_ == 0)
{
lean_ctor_set_tag(v___x_3075_, 4);
lean_ctor_set(v___x_3075_, 0, v___x_3087_);
v___x_3089_ = v___x_3075_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v___x_3087_);
v___x_3089_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
uint8_t v_tag_3090_; 
v_tag_3090_ = 0;
struct lean_results_1 _res = {v___x_3089_, v_tag_3090_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3101_; 
lean_del_object(v___x_3075_);
lean_dec(v___y_3067_);
lean_del_object(v___x_3065_);
lean_dec_ref(v_alts_3028_);
lean_dec(v_discr_3027_);
lean_dec_ref(v_resultType_3026_);
lean_dec(v_typeName_3025_);
lean_dec_ref_known(v_code_2803_, 1);
v_tag_3101_ = 1;
struct lean_results_1 _res = {v___y_3083_, v_tag_3101_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_3072_);
lean_dec_ref(v_env_3070_);
lean_dec(v___y_3067_);
lean_del_object(v___x_3065_);
lean_dec_ref(v_alts_3028_);
lean_dec(v_discr_3027_);
lean_dec_ref(v_resultType_3026_);
lean_dec(v_typeName_3025_);
lean_dec_ref_known(v_code_2803_, 1);
v___y_2811_ = v_a_2804_;
v___y_2812_ = v_a_2805_;
v___y_2813_ = v_a_2806_;
v___y_2814_ = v_a_2807_;
v___y_2815_ = v_a_2808_;
goto v___jp_2810_;
}
}
else
{
lean_dec(v___x_3071_);
lean_dec_ref(v_env_3070_);
lean_dec(v___y_3067_);
lean_del_object(v___x_3065_);
lean_dec_ref(v_alts_3028_);
lean_dec(v_discr_3027_);
lean_dec_ref(v_resultType_3026_);
lean_dec(v_typeName_3025_);
lean_dec_ref_known(v_code_2803_, 1);
v___y_2811_ = v_a_2804_;
v___y_2812_ = v_a_2805_;
v___y_2813_ = v_a_2806_;
v___y_2814_ = v_a_2807_;
v___y_2815_ = v_a_2808_;
goto v___jp_2810_;
}
}
else
{
uint8_t v_tag_3122_; 
lean_del_object(v___x_3065_);
lean_dec_ref(v_alts_3028_);
lean_dec(v_discr_3027_);
lean_dec_ref(v_resultType_3026_);
lean_dec(v_typeName_3025_);
lean_dec_ref_known(v_code_2803_, 1);
v_tag_3122_ = 1;
struct lean_results_1 _res = {v___y_3067_, v_tag_3122_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3128_; 
lean_dec_ref_known(v_code_2803_, 1);
lean_dec_ref(v_cases_3024_);
v_tag_3128_ = 1;
struct lean_results_1 _res = {v___y_3059_, v_tag_3128_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesTaskToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_object* v___y_3131_; uint8_t v___y_3132_; 
lean_dec_ref_known(v_code_2803_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesThunkToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
v___y_3131_ = _res.v0;
v___y_3132_ = _res.v1;
}
lean_dec_ref(v_cases_3024_);
struct lean_results_1 _res = {v___y_3131_, v___y_3132_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesFloatToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesStringToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesArrayToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesUIntToMono___redArg(v_cases_3024_, v___x_3041_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesUIntToMono___redArg(v_cases_3024_, v___x_3039_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesUIntToMono___redArg(v_cases_3024_, v___x_3037_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesUIntToMono___redArg(v_cases_3024_, v___x_3035_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesUIntToMono___redArg(v_cases_3024_, v___x_3033_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesIntToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
else
{
lean_dec_ref_known(v_code_2803_, 1);
return l_Lean_Compiler_LCNF_casesNatToMono___redArg(v_cases_3024_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_, v_a_2808_);
}
}
case 5:
{
uint8_t v_tag_3159_; 
v_tag_3159_ = 0;
struct lean_results_1 _res = {v_code_2803_, v_tag_3159_};
return _res;
}
case 6:
{
lean_object* v_type_3160_; lean_object* v___x_3162_; uint8_t v_isShared_3163_; uint8_t v_isSharedCheck_3171_; 
v_type_3160_ = lean_ctor_get(v_code_2803_, 0);
v_isSharedCheck_3171_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_3171_ == 0)
{
v___x_3162_ = v_code_2803_;
v_isShared_3163_ = v_isSharedCheck_3171_;
goto v_resetjp_3161_;
}
else
{
lean_inc(v_type_3160_);
lean_dec(v_code_2803_);
v___x_3162_ = lean_box(0);
v_isShared_3163_ = v_isSharedCheck_3171_;
goto v_resetjp_3161_;
}
v_resetjp_3161_:
{
lean_object* v___y_3164_; uint8_t v___y_3165_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_type_3160_, v_a_2807_, v_a_2808_);
v___y_3164_ = _res.v0;
v___y_3165_ = _res.v1;
}
lean_dec_ref(v_type_3160_);
if (v___y_3165_ == 0)
{
lean_object* v___x_3167_; 
if (v_isShared_3163_ == 0)
{
lean_ctor_set(v___x_3162_, 0, v___y_3164_);
v___x_3167_ = v___x_3162_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3169_; 
v_reuseFailAlloc_3169_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3169_, 0, v___y_3164_);
v___x_3167_ = v_reuseFailAlloc_3169_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
uint8_t v_tag_3168_; 
v_tag_3168_ = 0;
struct lean_results_1 _res = {v___x_3167_, v_tag_3168_};
return _res;
}
}
else
{
uint8_t v_tag_3170_; 
lean_del_object(v___x_3162_);
v_tag_3170_ = 1;
struct lean_results_1 _res = {v___y_3164_, v_tag_3170_};
return _res;
}
}
}
default: 
{
lean_object* v_decl_3172_; lean_object* v_k_3173_; 
v_decl_3172_ = lean_ctor_get(v_code_2803_, 0);
v_k_3173_ = lean_ctor_get(v_code_2803_, 1);
lean_inc_ref(v_k_3173_);
lean_inc_ref(v_decl_3172_);
v_decl_2820_ = v_decl_3172_;
v_k_2821_ = v_k_3173_;
v___y_2822_ = v_a_2804_;
v___y_2823_ = v_a_2805_;
v___y_2824_ = v_a_2806_;
v___y_2825_ = v_a_2807_;
v___y_2826_ = v_a_2808_;
goto v___jp_2819_;
}
}
v___jp_2810_:
{
lean_object* v___x_2816_; 
v___x_2816_ = lean_obj_once(&l_Lean_Compiler_LCNF_Code_toMono___closed__1, &l_Lean_Compiler_LCNF_Code_toMono___closed__1_once, _init_l_Lean_Compiler_LCNF_Code_toMono___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__3(v___x_2816_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_);
}
v___jp_2819_:
{
lean_object* v___y_2827_; uint8_t v___y_2828_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_toMono(v_decl_2820_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_);
v___y_2827_ = _res.v0;
v___y_2828_ = _res.v1;
}
if (v___y_2828_ == 0)
{
lean_object* v___y_2829_; uint8_t v___y_2830_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_k_2821_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_);
v___y_2829_ = _res.v0;
v___y_2830_ = _res.v1;
}
if (v___y_2830_ == 0)
{
switch(lean_ptr_tag(v_code_2803_))
{
case 1:
{
lean_object* v_decl_2831_; lean_object* v_k_2832_; size_t v___x_2833_; size_t v___x_2834_; uint8_t v___x_2835_; 
v_decl_2831_ = lean_ctor_get(v_code_2803_, 0);
v_k_2832_ = lean_ctor_get(v_code_2803_, 1);
v___x_2833_ = lean_ptr_addr(v_k_2832_);
v___x_2834_ = lean_ptr_addr(v___y_2829_);
v___x_2835_ = lean_usize_dec_eq(v___x_2833_, v___x_2834_);
if (v___x_2835_ == 0)
{
lean_object* v___x_2837_; uint8_t v_isShared_2838_; uint8_t v_isSharedCheck_2843_; 
v_isSharedCheck_2843_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_2843_ == 0)
{
lean_object* v_unused_2844_; lean_object* v_unused_2845_; 
v_unused_2844_ = lean_ctor_get(v_code_2803_, 1);
lean_dec(v_unused_2844_);
v_unused_2845_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_2845_);
v___x_2837_ = v_code_2803_;
v_isShared_2838_ = v_isSharedCheck_2843_;
goto v_resetjp_2836_;
}
else
{
lean_dec(v_code_2803_);
v___x_2837_ = lean_box(0);
v_isShared_2838_ = v_isSharedCheck_2843_;
goto v_resetjp_2836_;
}
v_resetjp_2836_:
{
lean_object* v___x_2840_; 
if (v_isShared_2838_ == 0)
{
lean_ctor_set(v___x_2837_, 1, v___y_2829_);
lean_ctor_set(v___x_2837_, 0, v___y_2827_);
v___x_2840_ = v___x_2837_;
goto v_reusejp_2839_;
}
else
{
lean_object* v_reuseFailAlloc_2842_; 
v_reuseFailAlloc_2842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2842_, 0, v___y_2827_);
lean_ctor_set(v_reuseFailAlloc_2842_, 1, v___y_2829_);
v___x_2840_ = v_reuseFailAlloc_2842_;
goto v_reusejp_2839_;
}
v_reusejp_2839_:
{
uint8_t v_tag_2841_; 
v_tag_2841_ = 0;
struct lean_results_1 _res = {v___x_2840_, v_tag_2841_};
return _res;
}
}
}
else
{
size_t v___x_2846_; size_t v___x_2847_; uint8_t v___x_2848_; 
v___x_2846_ = lean_ptr_addr(v_decl_2831_);
v___x_2847_ = lean_ptr_addr(v___y_2827_);
v___x_2848_ = lean_usize_dec_eq(v___x_2846_, v___x_2847_);
if (v___x_2848_ == 0)
{
lean_object* v___x_2850_; uint8_t v_isShared_2851_; uint8_t v_isSharedCheck_2856_; 
v_isSharedCheck_2856_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_2856_ == 0)
{
lean_object* v_unused_2857_; lean_object* v_unused_2858_; 
v_unused_2857_ = lean_ctor_get(v_code_2803_, 1);
lean_dec(v_unused_2857_);
v_unused_2858_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_2858_);
v___x_2850_ = v_code_2803_;
v_isShared_2851_ = v_isSharedCheck_2856_;
goto v_resetjp_2849_;
}
else
{
lean_dec(v_code_2803_);
v___x_2850_ = lean_box(0);
v_isShared_2851_ = v_isSharedCheck_2856_;
goto v_resetjp_2849_;
}
v_resetjp_2849_:
{
lean_object* v___x_2853_; 
if (v_isShared_2851_ == 0)
{
lean_ctor_set(v___x_2850_, 1, v___y_2829_);
lean_ctor_set(v___x_2850_, 0, v___y_2827_);
v___x_2853_ = v___x_2850_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2855_; 
v_reuseFailAlloc_2855_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2855_, 0, v___y_2827_);
lean_ctor_set(v_reuseFailAlloc_2855_, 1, v___y_2829_);
v___x_2853_ = v_reuseFailAlloc_2855_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
uint8_t v_tag_2854_; 
v_tag_2854_ = 0;
struct lean_results_1 _res = {v___x_2853_, v_tag_2854_};
return _res;
}
}
}
else
{
uint8_t v_tag_2859_; 
lean_dec(v___y_2829_);
lean_dec(v___y_2827_);
v_tag_2859_ = 0;
struct lean_results_1 _res = {v_code_2803_, v_tag_2859_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_2860_; lean_object* v_k_2861_; size_t v___x_2862_; size_t v___x_2863_; uint8_t v___x_2864_; 
v_decl_2860_ = lean_ctor_get(v_code_2803_, 0);
v_k_2861_ = lean_ctor_get(v_code_2803_, 1);
v___x_2862_ = lean_ptr_addr(v_k_2861_);
v___x_2863_ = lean_ptr_addr(v___y_2829_);
v___x_2864_ = lean_usize_dec_eq(v___x_2862_, v___x_2863_);
if (v___x_2864_ == 0)
{
lean_object* v___x_2866_; uint8_t v_isShared_2867_; uint8_t v_isSharedCheck_2872_; 
v_isSharedCheck_2872_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_2872_ == 0)
{
lean_object* v_unused_2873_; lean_object* v_unused_2874_; 
v_unused_2873_ = lean_ctor_get(v_code_2803_, 1);
lean_dec(v_unused_2873_);
v_unused_2874_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_2874_);
v___x_2866_ = v_code_2803_;
v_isShared_2867_ = v_isSharedCheck_2872_;
goto v_resetjp_2865_;
}
else
{
lean_dec(v_code_2803_);
v___x_2866_ = lean_box(0);
v_isShared_2867_ = v_isSharedCheck_2872_;
goto v_resetjp_2865_;
}
v_resetjp_2865_:
{
lean_object* v___x_2869_; 
if (v_isShared_2867_ == 0)
{
lean_ctor_set(v___x_2866_, 1, v___y_2829_);
lean_ctor_set(v___x_2866_, 0, v___y_2827_);
v___x_2869_ = v___x_2866_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v___y_2827_);
lean_ctor_set(v_reuseFailAlloc_2871_, 1, v___y_2829_);
v___x_2869_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
uint8_t v_tag_2870_; 
v_tag_2870_ = 0;
struct lean_results_1 _res = {v___x_2869_, v_tag_2870_};
return _res;
}
}
}
else
{
size_t v___x_2875_; size_t v___x_2876_; uint8_t v___x_2877_; 
v___x_2875_ = lean_ptr_addr(v_decl_2860_);
v___x_2876_ = lean_ptr_addr(v___y_2827_);
v___x_2877_ = lean_usize_dec_eq(v___x_2875_, v___x_2876_);
if (v___x_2877_ == 0)
{
lean_object* v___x_2879_; uint8_t v_isShared_2880_; uint8_t v_isSharedCheck_2885_; 
v_isSharedCheck_2885_ = !lean_is_exclusive(v_code_2803_);
if (v_isSharedCheck_2885_ == 0)
{
lean_object* v_unused_2886_; lean_object* v_unused_2887_; 
v_unused_2886_ = lean_ctor_get(v_code_2803_, 1);
lean_dec(v_unused_2886_);
v_unused_2887_ = lean_ctor_get(v_code_2803_, 0);
lean_dec(v_unused_2887_);
v___x_2879_ = v_code_2803_;
v_isShared_2880_ = v_isSharedCheck_2885_;
goto v_resetjp_2878_;
}
else
{
lean_dec(v_code_2803_);
v___x_2879_ = lean_box(0);
v_isShared_2880_ = v_isSharedCheck_2885_;
goto v_resetjp_2878_;
}
v_resetjp_2878_:
{
lean_object* v___x_2882_; 
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 1, v___y_2829_);
lean_ctor_set(v___x_2879_, 0, v___y_2827_);
v___x_2882_ = v___x_2879_;
goto v_reusejp_2881_;
}
else
{
lean_object* v_reuseFailAlloc_2884_; 
v_reuseFailAlloc_2884_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2884_, 0, v___y_2827_);
lean_ctor_set(v_reuseFailAlloc_2884_, 1, v___y_2829_);
v___x_2882_ = v_reuseFailAlloc_2884_;
goto v_reusejp_2881_;
}
v_reusejp_2881_:
{
uint8_t v_tag_2883_; 
v_tag_2883_ = 0;
struct lean_results_1 _res = {v___x_2882_, v_tag_2883_};
return _res;
}
}
}
else
{
uint8_t v_tag_2888_; 
lean_dec(v___y_2829_);
lean_dec(v___y_2827_);
v_tag_2888_ = 0;
struct lean_results_1 _res = {v_code_2803_, v_tag_2888_};
return _res;
}
}
}
default: 
{
lean_object* v___x_2889_; lean_object* v___x_2890_; uint8_t v_tag_2891_; 
lean_dec(v___y_2829_);
lean_dec(v___y_2827_);
lean_dec_ref(v_code_2803_);
v___x_2889_ = lean_obj_once(&l_Lean_Compiler_LCNF_Code_toMono___closed__4, &l_Lean_Compiler_LCNF_Code_toMono___closed__4_once, _init_l_Lean_Compiler_LCNF_Code_toMono___closed__4);
v___x_2890_ = l_panic___at___00Lean_Compiler_LCNF_Code_toMono_spec__2(v___x_2889_);
v_tag_2891_ = 0;
struct lean_results_1 _res = {v___x_2890_, v_tag_2891_};
return _res;
}
}
}
else
{
lean_dec(v___y_2827_);
lean_dec_ref(v_code_2803_);
struct lean_results_1 _res = {v___y_2829_, v___y_2830_};
return _res;
}
}
else
{
uint8_t v_tag_2892_; 
lean_dec_ref(v_k_2821_);
lean_dec_ref(v_code_2803_);
v_tag_2892_ = 1;
struct lean_results_1 _res = {v___y_2827_, v_tag_2892_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_toMono(lean_object* v_decl_3174_, lean_object* v_a_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_){
_start:
{
lean_object* v_params_3181_; lean_object* v_type_3182_; lean_object* v_value_3183_; uint8_t v___x_3184_; lean_object* v___y_3185_; uint8_t v___y_3186_; 
v_params_3181_ = lean_ctor_get(v_decl_3174_, 2);
v_type_3182_ = lean_ctor_get(v_decl_3174_, 3);
v_value_3183_ = lean_ctor_get(v_decl_3174_, 4);
v___x_3184_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_type_3182_, v_a_3178_, v_a_3179_);
v___y_3185_ = _res.v0;
v___y_3186_ = _res.v1;
}
if (v___y_3186_ == 0)
{
size_t v_sz_3187_; size_t v___x_3188_; lean_object* v___y_3189_; uint8_t v___y_3190_; 
v_sz_3187_ = lean_array_size(v_params_3181_);
v___x_3188_ = ((size_t)0ULL);
lean_inc_ref(v_params_3181_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___redArg(v_sz_3187_, v___x_3188_, v_params_3181_, v_a_3175_, v_a_3177_, v_a_3178_, v_a_3179_);
v___y_3189_ = _res.v0;
v___y_3190_ = _res.v1;
}
if (v___y_3190_ == 0)
{
lean_object* v___y_3191_; uint8_t v___y_3192_; 
lean_inc_ref(v_value_3183_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_value_3183_, v_a_3175_, v_a_3176_, v_a_3177_, v_a_3178_, v_a_3179_);
v___y_3191_ = _res.v0;
v___y_3192_ = _res.v1;
}
if (v___y_3192_ == 0)
{
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_3184_, v_decl_3174_, v___y_3185_, v___y_3189_, v___y_3191_, v_a_3177_);
}
else
{
uint8_t v_tag_3195_; 
lean_dec(v___y_3189_);
lean_dec(v___y_3185_);
lean_dec_ref(v_decl_3174_);
v_tag_3195_ = 1;
struct lean_results_1 _res = {v___y_3191_, v_tag_3195_};
return _res;
}
}
else
{
uint8_t v_tag_3196_; 
lean_dec(v___y_3185_);
lean_dec_ref(v_decl_3174_);
v_tag_3196_ = 1;
struct lean_results_1 _res = {v___y_3189_, v_tag_3196_};
return _res;
}
}
else
{
uint8_t v_tag_3197_; 
lean_dec_ref(v_decl_3174_);
v_tag_3197_ = 1;
struct lean_results_1 _res = {v___y_3185_, v_tag_3197_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_toMono___boxed(lean_object* v_decl_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_, lean_object* v_a_3201_, lean_object* v_a_3202_, lean_object* v_a_3203_, lean_object* v_a_3204_){
_start:
{
lean_object* v_res_3205_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_toMono(v_decl_3198_, v_a_3199_, v_a_3200_, v_a_3201_, v_a_3202_, v_a_3203_);
v_res_3205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3205_, 0, _res.v0);
}
lean_dec(v_a_3203_);
lean_dec_ref(v_a_3202_);
lean_dec(v_a_3201_);
lean_dec_ref(v_a_3200_);
lean_dec(v_a_3199_);
return v_res_3205_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__4___boxed(lean_object* v_sz_3206_, lean_object* v_i_3207_, lean_object* v_bs_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_){
_start:
{
size_t v_sz_boxed_3215_; size_t v_i_boxed_3216_; lean_object* v_res_3217_; 
v_sz_boxed_3215_ = lean_unbox_usize(v_sz_3206_);
lean_dec(v_sz_3206_);
v_i_boxed_3216_ = lean_unbox_usize(v_i_3207_);
lean_dec(v_i_3207_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__4(v_sz_boxed_3215_, v_i_boxed_3216_, v_bs_3208_, v___y_3209_, v___y_3210_, v___y_3211_, v___y_3212_, v___y_3213_);
v_res_3217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3217_, 0, _res.v0);
}
lean_dec(v___y_3213_);
lean_dec_ref(v___y_3212_);
lean_dec(v___y_3211_);
lean_dec_ref(v___y_3210_);
lean_dec(v___y_3209_);
return v_res_3217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesNatToMono___redArg___boxed(lean_object* v_c_3218_, lean_object* v_a_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_, lean_object* v_a_3224_){
_start:
{
lean_object* v_res_3225_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesNatToMono___redArg(v_c_3218_, v_a_3219_, v_a_3220_, v_a_3221_, v_a_3222_, v_a_3223_);
v_res_3225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3225_, 0, _res.v0);
}
lean_dec(v_a_3223_);
lean_dec_ref(v_a_3222_);
lean_dec(v_a_3221_);
lean_dec_ref(v_a_3220_);
lean_dec(v_a_3219_);
return v_res_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___redArg___boxed(lean_object* v_c_3226_, lean_object* v_uintName_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_){
_start:
{
lean_object* v_res_3234_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesUIntToMono___redArg(v_c_3226_, v_uintName_3227_, v_a_3228_, v_a_3229_, v_a_3230_, v_a_3231_, v_a_3232_);
v_res_3234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3234_, 0, _res.v0);
}
lean_dec(v_a_3232_);
lean_dec_ref(v_a_3231_);
lean_dec(v_a_3230_);
lean_dec_ref(v_a_3229_);
lean_dec(v_a_3228_);
return v_res_3234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg___boxed(lean_object* v_c_3235_, lean_object* v_a_3236_, lean_object* v_a_3237_, lean_object* v_a_3238_, lean_object* v_a_3239_, lean_object* v_a_3240_, lean_object* v_a_3241_){
_start:
{
lean_object* v_res_3242_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg(v_c_3235_, v_a_3236_, v_a_3237_, v_a_3238_, v_a_3239_, v_a_3240_);
v_res_3242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3242_, 0, _res.v0);
}
lean_dec(v_a_3240_);
lean_dec_ref(v_a_3239_);
lean_dec(v_a_3238_);
lean_dec_ref(v_a_3237_);
lean_dec(v_a_3236_);
return v_res_3242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg___boxed(lean_object* v_c_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_){
_start:
{
lean_object* v_res_3250_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg(v_c_3243_, v_a_3244_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
v_res_3250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3250_, 0, _res.v0);
}
lean_dec(v_a_3248_);
lean_dec_ref(v_a_3247_);
lean_dec(v_a_3246_);
lean_dec_ref(v_a_3245_);
lean_dec(v_a_3244_);
return v_res_3250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg___boxed(lean_object* v_c_3251_, lean_object* v_a_3252_, lean_object* v_a_3253_, lean_object* v_a_3254_, lean_object* v_a_3255_, lean_object* v_a_3256_, lean_object* v_a_3257_){
_start:
{
lean_object* v_res_3258_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg(v_c_3251_, v_a_3252_, v_a_3253_, v_a_3254_, v_a_3255_, v_a_3256_);
v_res_3258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3258_, 0, _res.v0);
}
lean_dec(v_a_3256_);
lean_dec_ref(v_a_3255_);
lean_dec(v_a_3254_);
lean_dec_ref(v_a_3253_);
lean_dec(v_a_3252_);
return v_res_3258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloatToMono___redArg___boxed(lean_object* v_c_3259_, lean_object* v_a_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_){
_start:
{
lean_object* v_res_3266_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesFloatToMono___redArg(v_c_3259_, v_a_3260_, v_a_3261_, v_a_3262_, v_a_3263_, v_a_3264_);
v_res_3266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3266_, 0, _res.v0);
}
lean_dec(v_a_3264_);
lean_dec_ref(v_a_3263_);
lean_dec(v_a_3262_);
lean_dec_ref(v_a_3261_);
lean_dec(v_a_3260_);
return v_res_3266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesStringToMono___redArg___boxed(lean_object* v_c_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_){
_start:
{
lean_object* v_res_3274_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesStringToMono___redArg(v_c_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_);
v_res_3274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3274_, 0, _res.v0);
}
lean_dec(v_a_3272_);
lean_dec_ref(v_a_3271_);
lean_dec(v_a_3270_);
lean_dec_ref(v_a_3269_);
lean_dec(v_a_3268_);
return v_res_3274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6___boxed(lean_object* v___x_3275_, lean_object* v___x_3276_, lean_object* v_sz_3277_, lean_object* v_i_3278_, lean_object* v_bs_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_){
_start:
{
uint8_t v___x_30869__boxed_3286_; size_t v_sz_boxed_3287_; size_t v_i_boxed_3288_; lean_object* v_res_3289_; 
v___x_30869__boxed_3286_ = lean_unbox(v___x_3276_);
v_sz_boxed_3287_ = lean_unbox_usize(v_sz_3277_);
lean_dec(v_sz_3277_);
v_i_boxed_3288_ = lean_unbox_usize(v_i_3278_);
lean_dec(v_i_3278_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Code_toMono_spec__6(v___x_3275_, v___x_30869__boxed_3286_, v_sz_boxed_3287_, v_i_boxed_3288_, v_bs_3279_, v___y_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_);
v_res_3289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3289_, 0, _res.v0);
}
lean_dec(v___y_3284_);
lean_dec_ref(v___y_3283_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___x_3275_);
return v_res_3289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___redArg___boxed(lean_object* v_c_3290_, lean_object* v_a_3291_, lean_object* v_a_3292_, lean_object* v_a_3293_, lean_object* v_a_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_){
_start:
{
lean_object* v_res_3297_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesArrayToMono___redArg(v_c_3290_, v_a_3291_, v_a_3292_, v_a_3293_, v_a_3294_, v_a_3295_);
v_res_3297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3297_, 0, _res.v0);
}
lean_dec(v_a_3295_);
lean_dec_ref(v_a_3294_);
lean_dec(v_a_3293_);
lean_dec_ref(v_a_3292_);
lean_dec(v_a_3291_);
return v_res_3297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___redArg___boxed(lean_object* v_c_3298_, lean_object* v_a_3299_, lean_object* v_a_3300_, lean_object* v_a_3301_, lean_object* v_a_3302_, lean_object* v_a_3303_, lean_object* v_a_3304_){
_start:
{
lean_object* v_res_3305_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesTaskToMono___redArg(v_c_3298_, v_a_3299_, v_a_3300_, v_a_3301_, v_a_3302_, v_a_3303_);
v_res_3305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3305_, 0, _res.v0);
}
lean_dec(v_a_3303_);
lean_dec_ref(v_a_3302_);
lean_dec(v_a_3301_);
lean_dec_ref(v_a_3300_);
lean_dec(v_a_3299_);
return v_res_3305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesIntToMono___redArg___boxed(lean_object* v_c_3306_, lean_object* v_a_3307_, lean_object* v_a_3308_, lean_object* v_a_3309_, lean_object* v_a_3310_, lean_object* v_a_3311_, lean_object* v_a_3312_){
_start:
{
lean_object* v_res_3313_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesIntToMono___redArg(v_c_3306_, v_a_3307_, v_a_3308_, v_a_3309_, v_a_3310_, v_a_3311_);
v_res_3313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3313_, 0, _res.v0);
}
lean_dec(v_a_3311_);
lean_dec_ref(v_a_3310_);
lean_dec(v_a_3309_);
lean_dec_ref(v_a_3308_);
lean_dec(v_a_3307_);
return v_res_3313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_trivialStructToMono___boxed(lean_object* v_info_3314_, lean_object* v_c_3315_, lean_object* v_a_3316_, lean_object* v_a_3317_, lean_object* v_a_3318_, lean_object* v_a_3319_, lean_object* v_a_3320_, lean_object* v_a_3321_){
_start:
{
lean_object* v_res_3322_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_trivialStructToMono(v_info_3314_, v_c_3315_, v_a_3316_, v_a_3317_, v_a_3318_, v_a_3319_, v_a_3320_);
v_res_3322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3322_, 0, _res.v0);
}
lean_dec(v_a_3320_);
lean_dec_ref(v_a_3319_);
lean_dec(v_a_3318_);
lean_dec_ref(v_a_3317_);
lean_dec(v_a_3316_);
lean_dec_ref(v_info_3314_);
return v_res_3322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20___boxed(lean_object* v___x_3323_, lean_object* v_sz_3324_, lean_object* v_i_3325_, lean_object* v_bs_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_, lean_object* v___y_3331_, lean_object* v___y_3332_){
_start:
{
size_t v_sz_boxed_3333_; size_t v_i_boxed_3334_; lean_object* v_res_3335_; 
v_sz_boxed_3333_ = lean_unbox_usize(v_sz_3324_);
lean_dec(v_sz_3324_);
v_i_boxed_3334_ = lean_unbox_usize(v_i_3325_);
lean_dec(v_i_3325_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesNatToMono_spec__20(v___x_3323_, v_sz_boxed_3333_, v_i_boxed_3334_, v_bs_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, v___y_3331_);
v_res_3335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3335_, 0, _res.v0);
}
lean_dec(v___y_3331_);
lean_dec_ref(v___y_3330_);
lean_dec(v___y_3329_);
lean_dec_ref(v___y_3328_);
lean_dec(v___y_3327_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___redArg___boxed(lean_object* v_c_3336_, lean_object* v_a_3337_, lean_object* v_a_3338_, lean_object* v_a_3339_, lean_object* v_a_3340_, lean_object* v_a_3341_, lean_object* v_a_3342_){
_start:
{
lean_object* v_res_3343_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesThunkToMono___redArg(v_c_3336_, v_a_3337_, v_a_3338_, v_a_3339_, v_a_3340_, v_a_3341_);
v_res_3343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3343_, 0, _res.v0);
}
lean_dec(v_a_3341_);
lean_dec_ref(v_a_3340_);
lean_dec(v_a_3339_);
lean_dec_ref(v_a_3338_);
lean_dec(v_a_3337_);
lean_dec_ref(v_c_3336_);
return v_res_3343_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18___boxed(lean_object* v___x_3344_, lean_object* v_sz_3345_, lean_object* v_i_3346_, lean_object* v_bs_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_){
_start:
{
size_t v_sz_boxed_3354_; size_t v_i_boxed_3355_; lean_object* v_res_3356_; 
v_sz_boxed_3354_ = lean_unbox_usize(v_sz_3345_);
lean_dec(v_sz_3345_);
v_i_boxed_3355_ = lean_unbox_usize(v_i_3346_);
lean_dec(v_i_3346_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_casesIntToMono_spec__18(v___x_3344_, v_sz_boxed_3354_, v_i_boxed_3355_, v_bs_3347_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_);
v_res_3356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3356_, 0, _res.v0);
}
lean_dec(v___y_3352_);
lean_dec_ref(v___y_3351_);
lean_dec(v___y_3350_);
lean_dec_ref(v___y_3349_);
lean_dec(v___y_3348_);
return v_res_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_toMono___boxed(lean_object* v_code_3357_, lean_object* v_a_3358_, lean_object* v_a_3359_, lean_object* v_a_3360_, lean_object* v_a_3361_, lean_object* v_a_3362_, lean_object* v_a_3363_){
_start:
{
lean_object* v_res_3364_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_toMono(v_code_3357_, v_a_3358_, v_a_3359_, v_a_3360_, v_a_3361_, v_a_3362_);
v_res_3364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3364_, 0, _res.v0);
}
lean_dec(v_a_3362_);
lean_dec_ref(v_a_3361_);
lean_dec(v_a_3360_);
lean_dec_ref(v_a_3359_);
lean_dec(v_a_3358_);
return v_res_3364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesTaskToMono(lean_object* v_c_3365_, lean_object* v_x_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_){
_start:
{
return l_Lean_Compiler_LCNF_casesTaskToMono___redArg(v_c_3365_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_, v_a_3371_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesTaskToMono___boxed(lean_object* v_c_3375_, lean_object* v_x_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_, lean_object* v_a_3379_, lean_object* v_a_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_){
_start:
{
lean_object* v_res_3383_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesTaskToMono(v_c_3375_, v_x_3376_, v_a_3377_, v_a_3378_, v_a_3379_, v_a_3380_, v_a_3381_);
v_res_3383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3383_, 0, _res.v0);
}
lean_dec(v_a_3381_);
lean_dec_ref(v_a_3380_);
lean_dec(v_a_3379_);
lean_dec_ref(v_a_3378_);
lean_dec(v_a_3377_);
return v_res_3383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesThunkToMono(lean_object* v_c_3384_, lean_object* v_x_3385_, lean_object* v_a_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_){
_start:
{
return l_Lean_Compiler_LCNF_casesThunkToMono___redArg(v_c_3384_, v_a_3386_, v_a_3387_, v_a_3388_, v_a_3389_, v_a_3390_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesThunkToMono___boxed(lean_object* v_c_3394_, lean_object* v_x_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_){
_start:
{
lean_object* v_res_3402_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesThunkToMono(v_c_3394_, v_x_3395_, v_a_3396_, v_a_3397_, v_a_3398_, v_a_3399_, v_a_3400_);
v_res_3402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3402_, 0, _res.v0);
}
lean_dec(v_a_3400_);
lean_dec_ref(v_a_3399_);
lean_dec(v_a_3398_);
lean_dec_ref(v_a_3397_);
lean_dec(v_a_3396_);
lean_dec_ref(v_c_3394_);
return v_res_3402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloat32ToMono(lean_object* v_c_3403_, lean_object* v_x_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_, lean_object* v_a_3408_, lean_object* v_a_3409_){
_start:
{
return l_Lean_Compiler_LCNF_casesFloat32ToMono___redArg(v_c_3403_, v_a_3405_, v_a_3406_, v_a_3407_, v_a_3408_, v_a_3409_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloat32ToMono___boxed(lean_object* v_c_3413_, lean_object* v_x_3414_, lean_object* v_a_3415_, lean_object* v_a_3416_, lean_object* v_a_3417_, lean_object* v_a_3418_, lean_object* v_a_3419_, lean_object* v_a_3420_){
_start:
{
lean_object* v_res_3421_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesFloat32ToMono(v_c_3413_, v_x_3414_, v_a_3415_, v_a_3416_, v_a_3417_, v_a_3418_, v_a_3419_);
v_res_3421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3421_, 0, _res.v0);
}
lean_dec(v_a_3419_);
lean_dec_ref(v_a_3418_);
lean_dec(v_a_3417_);
lean_dec_ref(v_a_3416_);
lean_dec(v_a_3415_);
return v_res_3421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloatToMono(lean_object* v_c_3422_, lean_object* v_x_3423_, lean_object* v_a_3424_, lean_object* v_a_3425_, lean_object* v_a_3426_, lean_object* v_a_3427_, lean_object* v_a_3428_){
_start:
{
return l_Lean_Compiler_LCNF_casesFloatToMono___redArg(v_c_3422_, v_a_3424_, v_a_3425_, v_a_3426_, v_a_3427_, v_a_3428_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloatToMono___boxed(lean_object* v_c_3432_, lean_object* v_x_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_, lean_object* v_a_3437_, lean_object* v_a_3438_, lean_object* v_a_3439_){
_start:
{
lean_object* v_res_3440_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesFloatToMono(v_c_3432_, v_x_3433_, v_a_3434_, v_a_3435_, v_a_3436_, v_a_3437_, v_a_3438_);
v_res_3440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3440_, 0, _res.v0);
}
lean_dec(v_a_3438_);
lean_dec_ref(v_a_3437_);
lean_dec(v_a_3436_);
lean_dec_ref(v_a_3435_);
lean_dec(v_a_3434_);
return v_res_3440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesStringToMono(lean_object* v_c_3441_, lean_object* v_x_3442_, lean_object* v_a_3443_, lean_object* v_a_3444_, lean_object* v_a_3445_, lean_object* v_a_3446_, lean_object* v_a_3447_){
_start:
{
return l_Lean_Compiler_LCNF_casesStringToMono___redArg(v_c_3441_, v_a_3443_, v_a_3444_, v_a_3445_, v_a_3446_, v_a_3447_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesStringToMono___boxed(lean_object* v_c_3451_, lean_object* v_x_3452_, lean_object* v_a_3453_, lean_object* v_a_3454_, lean_object* v_a_3455_, lean_object* v_a_3456_, lean_object* v_a_3457_, lean_object* v_a_3458_){
_start:
{
lean_object* v_res_3459_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesStringToMono(v_c_3451_, v_x_3452_, v_a_3453_, v_a_3454_, v_a_3455_, v_a_3456_, v_a_3457_);
v_res_3459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3459_, 0, _res.v0);
}
lean_dec(v_a_3457_);
lean_dec_ref(v_a_3456_);
lean_dec(v_a_3455_);
lean_dec_ref(v_a_3454_);
lean_dec(v_a_3453_);
return v_res_3459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesFloatArrayToMono(lean_object* v_c_3460_, lean_object* v_x_3461_, lean_object* v_a_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_){
_start:
{
return l_Lean_Compiler_LCNF_casesFloatArrayToMono___redArg(v_c_3460_, v_a_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesFloatArrayToMono___boxed(lean_object* v_c_3470_, lean_object* v_x_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_, lean_object* v_a_3475_, lean_object* v_a_3476_, lean_object* v_a_3477_){
_start:
{
lean_object* v_res_3478_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesFloatArrayToMono(v_c_3470_, v_x_3471_, v_a_3472_, v_a_3473_, v_a_3474_, v_a_3475_, v_a_3476_);
v_res_3478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3478_, 0, _res.v0);
}
lean_dec(v_a_3476_);
lean_dec_ref(v_a_3475_);
lean_dec(v_a_3474_);
lean_dec_ref(v_a_3473_);
lean_dec(v_a_3472_);
return v_res_3478_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesByteArrayToMono(lean_object* v_c_3479_, lean_object* v_x_3480_, lean_object* v_a_3481_, lean_object* v_a_3482_, lean_object* v_a_3483_, lean_object* v_a_3484_, lean_object* v_a_3485_){
_start:
{
return l_Lean_Compiler_LCNF_casesByteArrayToMono___redArg(v_c_3479_, v_a_3481_, v_a_3482_, v_a_3483_, v_a_3484_, v_a_3485_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesByteArrayToMono___boxed(lean_object* v_c_3489_, lean_object* v_x_3490_, lean_object* v_a_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_){
_start:
{
lean_object* v_res_3497_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesByteArrayToMono(v_c_3489_, v_x_3490_, v_a_3491_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_);
v_res_3497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3497_, 0, _res.v0);
}
lean_dec(v_a_3495_);
lean_dec_ref(v_a_3494_);
lean_dec(v_a_3493_);
lean_dec_ref(v_a_3492_);
lean_dec(v_a_3491_);
return v_res_3497_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesArrayToMono(lean_object* v_c_3498_, lean_object* v_x_3499_, lean_object* v_a_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_){
_start:
{
return l_Lean_Compiler_LCNF_casesArrayToMono___redArg(v_c_3498_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_, v_a_3504_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesArrayToMono___boxed(lean_object* v_c_3508_, lean_object* v_x_3509_, lean_object* v_a_3510_, lean_object* v_a_3511_, lean_object* v_a_3512_, lean_object* v_a_3513_, lean_object* v_a_3514_, lean_object* v_a_3515_){
_start:
{
lean_object* v_res_3516_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesArrayToMono(v_c_3508_, v_x_3509_, v_a_3510_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_);
v_res_3516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3516_, 0, _res.v0);
}
lean_dec(v_a_3514_);
lean_dec_ref(v_a_3513_);
lean_dec(v_a_3512_);
lean_dec_ref(v_a_3511_);
lean_dec(v_a_3510_);
return v_res_3516_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesUIntToMono(lean_object* v_c_3517_, lean_object* v_uintName_3518_, lean_object* v_x_3519_, lean_object* v_a_3520_, lean_object* v_a_3521_, lean_object* v_a_3522_, lean_object* v_a_3523_, lean_object* v_a_3524_){
_start:
{
return l_Lean_Compiler_LCNF_casesUIntToMono___redArg(v_c_3517_, v_uintName_3518_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesUIntToMono___boxed(lean_object* v_c_3528_, lean_object* v_uintName_3529_, lean_object* v_x_3530_, lean_object* v_a_3531_, lean_object* v_a_3532_, lean_object* v_a_3533_, lean_object* v_a_3534_, lean_object* v_a_3535_, lean_object* v_a_3536_){
_start:
{
lean_object* v_res_3537_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesUIntToMono(v_c_3528_, v_uintName_3529_, v_x_3530_, v_a_3531_, v_a_3532_, v_a_3533_, v_a_3534_, v_a_3535_);
v_res_3537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3537_, 0, _res.v0);
}
lean_dec(v_a_3535_);
lean_dec_ref(v_a_3534_);
lean_dec(v_a_3533_);
lean_dec_ref(v_a_3532_);
lean_dec(v_a_3531_);
return v_res_3537_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesIntToMono(lean_object* v_c_3538_, lean_object* v_x_3539_, lean_object* v_a_3540_, lean_object* v_a_3541_, lean_object* v_a_3542_, lean_object* v_a_3543_, lean_object* v_a_3544_){
_start:
{
return l_Lean_Compiler_LCNF_casesIntToMono___redArg(v_c_3538_, v_a_3540_, v_a_3541_, v_a_3542_, v_a_3543_, v_a_3544_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesIntToMono___boxed(lean_object* v_c_3548_, lean_object* v_x_3549_, lean_object* v_a_3550_, lean_object* v_a_3551_, lean_object* v_a_3552_, lean_object* v_a_3553_, lean_object* v_a_3554_, lean_object* v_a_3555_){
_start:
{
lean_object* v_res_3556_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesIntToMono(v_c_3548_, v_x_3549_, v_a_3550_, v_a_3551_, v_a_3552_, v_a_3553_, v_a_3554_);
v_res_3556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3556_, 0, _res.v0);
}
lean_dec(v_a_3554_);
lean_dec_ref(v_a_3553_);
lean_dec(v_a_3552_);
lean_dec_ref(v_a_3551_);
lean_dec(v_a_3550_);
return v_res_3556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_casesNatToMono(lean_object* v_c_3557_, lean_object* v_x_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_, lean_object* v_a_3561_, lean_object* v_a_3562_, lean_object* v_a_3563_){
_start:
{
return l_Lean_Compiler_LCNF_casesNatToMono___redArg(v_c_3557_, v_a_3559_, v_a_3560_, v_a_3561_, v_a_3562_, v_a_3563_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_casesNatToMono___boxed(lean_object* v_c_3567_, lean_object* v_x_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_, lean_object* v_a_3574_){
_start:
{
lean_object* v_res_3575_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_casesNatToMono(v_c_3567_, v_x_3568_, v_a_3569_, v_a_3570_, v_a_3571_, v_a_3572_, v_a_3573_);
v_res_3575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3575_, 0, _res.v0);
}
lean_dec(v_a_3573_);
lean_dec_ref(v_a_3572_);
lean_dec(v_a_3571_);
lean_dec_ref(v_a_3570_);
lean_dec(v_a_3569_);
return v_res_3575_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0(size_t v_sz_3576_, size_t v_i_3577_, lean_object* v_bs_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___redArg(v_sz_3576_, v_i_3577_, v_bs_3578_, v___y_3579_, v___y_3581_, v___y_3582_, v___y_3583_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___boxed(lean_object* v_sz_3587_, lean_object* v_i_3588_, lean_object* v_bs_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_, lean_object* v___y_3595_){
_start:
{
size_t v_sz_boxed_3596_; size_t v_i_boxed_3597_; lean_object* v_res_3598_; 
v_sz_boxed_3596_ = lean_unbox_usize(v_sz_3587_);
lean_dec(v_sz_3587_);
v_i_boxed_3597_ = lean_unbox_usize(v_i_3588_);
lean_dec(v_i_3588_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0(v_sz_boxed_3596_, v_i_boxed_3597_, v_bs_3589_, v___y_3590_, v___y_3591_, v___y_3592_, v___y_3593_, v___y_3594_);
v_res_3598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3598_, 0, _res.v0);
}
lean_dec(v___y_3594_);
lean_dec_ref(v___y_3593_);
lean_dec(v___y_3592_);
lean_dec_ref(v___y_3591_);
lean_dec(v___y_3590_);
return v_res_3598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0___redArg(lean_object* v_f_3599_, lean_object* v_v_3600_, lean_object* v___y_3601_, lean_object* v___y_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_){
_start:
{
if (lean_ptr_tag(v_v_3600_) == 0)
{
lean_object* v_code_3607_; lean_object* v___x_3609_; uint8_t v_isShared_3610_; uint8_t v_isSharedCheck_3619_; 
v_code_3607_ = lean_ctor_get(v_v_3600_, 0);
v_isSharedCheck_3619_ = !lean_is_exclusive(v_v_3600_);
if (v_isSharedCheck_3619_ == 0)
{
v___x_3609_ = v_v_3600_;
v_isShared_3610_ = v_isSharedCheck_3619_;
goto v_resetjp_3608_;
}
else
{
lean_inc(v_code_3607_);
lean_dec(v_v_3600_);
v___x_3609_ = lean_box(0);
v_isShared_3610_ = v_isSharedCheck_3619_;
goto v_resetjp_3608_;
}
v_resetjp_3608_:
{
lean_object* v___x_3611_; 
lean_inc(v___y_3605_);
lean_inc_ref(v___y_3604_);
lean_inc(v___y_3603_);
lean_inc_ref(v___y_3602_);
lean_inc(v___y_3601_);
v___x_3611_ = lean_apply_7(v_f_3599_, v_code_3607_, v___y_3601_, v___y_3602_, v___y_3603_, v___y_3604_, v___y_3605_, lean_box(0));
if (lean_ptr_tag(v___x_3611_) == 0)
{
lean_object* v_a_3612_; lean_object* v___x_3614_; 
v_a_3612_ = lean_ctor_get(v___x_3611_, 0);
lean_inc(v_a_3612_);
lean_dec_ref_known(v___x_3611_, 1);
if (v_isShared_3610_ == 0)
{
lean_ctor_set(v___x_3609_, 0, v_a_3612_);
v___x_3614_ = v___x_3609_;
goto v_reusejp_3613_;
}
else
{
lean_object* v_reuseFailAlloc_3616_; 
v_reuseFailAlloc_3616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3616_, 0, v_a_3612_);
v___x_3614_ = v_reuseFailAlloc_3616_;
goto v_reusejp_3613_;
}
v_reusejp_3613_:
{
uint8_t v_tag_3615_; 
v_tag_3615_ = 0;
struct lean_results_1 _res = {v___x_3614_, v_tag_3615_};
return _res;
}
}
else
{
lean_object* v_a_3617_; uint8_t v_tag_3618_; 
lean_del_object(v___x_3609_);
v_a_3617_ = lean_ctor_get(v___x_3611_, 0);
lean_inc(v_a_3617_);
lean_dec_ref_known(v___x_3611_, 1);
v_tag_3618_ = 1;
struct lean_results_1 _res = {v_a_3617_, v_tag_3618_};
return _res;
}
}
}
else
{
uint8_t v_tag_3620_; 
lean_dec_ref(v_f_3599_);
v_tag_3620_ = 0;
struct lean_results_1 _res = {v_v_3600_, v_tag_3620_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0___redArg___boxed(lean_object* v_f_3621_, lean_object* v_v_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_){
_start:
{
lean_object* v_res_3629_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0___redArg(v_f_3621_, v_v_3622_, v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_);
v_res_3629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3629_, 0, _res.v0);
}
lean_dec(v___y_3627_);
lean_dec_ref(v___y_3626_);
lean_dec(v___y_3625_);
lean_dec_ref(v___y_3624_);
lean_dec(v___y_3623_);
return v_res_3629_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0(uint8_t v_pu_3630_, lean_object* v_f_3631_, lean_object* v_v_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0___redArg(v_f_3631_, v_v_3632_, v___y_3633_, v___y_3634_, v___y_3635_, v___y_3636_, v___y_3637_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0___boxed(lean_object* v_pu_3641_, lean_object* v_f_3642_, lean_object* v_v_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_){
_start:
{
uint8_t v_pu_boxed_3650_; lean_object* v_res_3651_; 
v_pu_boxed_3650_ = lean_unbox(v_pu_3641_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0(v_pu_boxed_3650_, v_f_3642_, v_v_3643_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_);
v_res_3651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3651_, 0, _res.v0);
}
lean_dec(v___y_3648_);
lean_dec_ref(v___y_3647_);
lean_dec(v___y_3646_);
lean_dec_ref(v___y_3645_);
lean_dec(v___y_3644_);
return v_res_3651_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go(lean_object* v_decl_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_, lean_object* v_a_3656_, lean_object* v_a_3657_, lean_object* v_a_3658_){
_start:
{
lean_object* v_toSignature_3660_; lean_object* v_value_3661_; uint8_t v_recursive_3662_; lean_object* v_inlineAttr_x3f_3663_; lean_object* v___x_3665_; uint8_t v_isShared_3666_; uint8_t v_isSharedCheck_3699_; 
v_toSignature_3660_ = lean_ctor_get(v_decl_3653_, 0);
v_value_3661_ = lean_ctor_get(v_decl_3653_, 1);
v_recursive_3662_ = lean_ctor_get_uint8(v_decl_3653_, sizeof(void*)*3);
v_inlineAttr_x3f_3663_ = lean_ctor_get(v_decl_3653_, 2);
v_isSharedCheck_3699_ = !lean_is_exclusive(v_decl_3653_);
if (v_isSharedCheck_3699_ == 0)
{
v___x_3665_ = v_decl_3653_;
v_isShared_3666_ = v_isSharedCheck_3699_;
goto v_resetjp_3664_;
}
else
{
lean_inc(v_inlineAttr_x3f_3663_);
lean_inc(v_value_3661_);
lean_inc(v_toSignature_3660_);
lean_dec(v_decl_3653_);
v___x_3665_ = lean_box(0);
v_isShared_3666_ = v_isSharedCheck_3699_;
goto v_resetjp_3664_;
}
v_resetjp_3664_:
{
lean_object* v_name_3667_; lean_object* v_type_3668_; lean_object* v_params_3669_; uint8_t v_safe_3670_; lean_object* v___x_3672_; uint8_t v_isShared_3673_; uint8_t v_isSharedCheck_3697_; 
v_name_3667_ = lean_ctor_get(v_toSignature_3660_, 0);
v_type_3668_ = lean_ctor_get(v_toSignature_3660_, 2);
v_params_3669_ = lean_ctor_get(v_toSignature_3660_, 3);
v_safe_3670_ = lean_ctor_get_uint8(v_toSignature_3660_, sizeof(void*)*4);
v_isSharedCheck_3697_ = !lean_is_exclusive(v_toSignature_3660_);
if (v_isSharedCheck_3697_ == 0)
{
lean_object* v_unused_3698_; 
v_unused_3698_ = lean_ctor_get(v_toSignature_3660_, 1);
lean_dec(v_unused_3698_);
v___x_3672_ = v_toSignature_3660_;
v_isShared_3673_ = v_isSharedCheck_3697_;
goto v_resetjp_3671_;
}
else
{
lean_inc(v_params_3669_);
lean_inc(v_type_3668_);
lean_inc(v_name_3667_);
lean_dec(v_toSignature_3660_);
v___x_3672_ = lean_box(0);
v_isShared_3673_ = v_isSharedCheck_3697_;
goto v_resetjp_3671_;
}
v_resetjp_3671_:
{
lean_object* v___f_3674_; lean_object* v___y_3675_; uint8_t v___y_3676_; 
v___f_3674_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go___closed__0));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMonoType(v_type_3668_, v_a_3657_, v_a_3658_);
v___y_3675_ = _res.v0;
v___y_3676_ = _res.v1;
}
lean_dec_ref(v_type_3668_);
if (v___y_3676_ == 0)
{
size_t v_sz_3677_; size_t v___x_3678_; lean_object* v___y_3679_; uint8_t v___y_3680_; 
v_sz_3677_ = lean_array_size(v_params_3669_);
v___x_3678_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_FunDecl_toMono_spec__0___redArg(v_sz_3677_, v___x_3678_, v_params_3669_, v_a_3654_, v_a_3656_, v_a_3657_, v_a_3658_);
v___y_3679_ = _res.v0;
v___y_3680_ = _res.v1;
}
if (v___y_3680_ == 0)
{
lean_object* v___y_3681_; uint8_t v___y_3682_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00__private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go_spec__0___redArg(v___f_3674_, v_value_3661_, v_a_3654_, v_a_3655_, v_a_3656_, v_a_3657_, v_a_3658_);
v___y_3681_ = _res.v0;
v___y_3682_ = _res.v1;
}
if (v___y_3682_ == 0)
{
lean_object* v___x_3683_; lean_object* v___x_3685_; 
v___x_3683_ = lean_box(0);
if (v_isShared_3673_ == 0)
{
lean_ctor_set(v___x_3672_, 3, v___y_3679_);
lean_ctor_set(v___x_3672_, 2, v___y_3675_);
lean_ctor_set(v___x_3672_, 1, v___x_3683_);
v___x_3685_ = v___x_3672_;
goto v_reusejp_3684_;
}
else
{
lean_object* v_reuseFailAlloc_3693_; 
v_reuseFailAlloc_3693_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3693_, 0, v_name_3667_);
lean_ctor_set(v_reuseFailAlloc_3693_, 1, v___x_3683_);
lean_ctor_set(v_reuseFailAlloc_3693_, 2, v___y_3675_);
lean_ctor_set(v_reuseFailAlloc_3693_, 3, v___y_3679_);
lean_ctor_set_uint8(v_reuseFailAlloc_3693_, sizeof(void*)*4, v_safe_3670_);
v___x_3685_ = v_reuseFailAlloc_3693_;
goto v_reusejp_3684_;
}
v_reusejp_3684_:
{
lean_object* v___x_3687_; 
if (v_isShared_3666_ == 0)
{
lean_ctor_set(v___x_3665_, 1, v___y_3681_);
lean_ctor_set(v___x_3665_, 0, v___x_3685_);
v___x_3687_ = v___x_3665_;
goto v_reusejp_3686_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v___x_3685_);
lean_ctor_set(v_reuseFailAlloc_3692_, 1, v___y_3681_);
lean_ctor_set(v_reuseFailAlloc_3692_, 2, v_inlineAttr_x3f_3663_);
lean_ctor_set_uint8(v_reuseFailAlloc_3692_, sizeof(void*)*3, v_recursive_3662_);
v___x_3687_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3686_;
}
v_reusejp_3686_:
{
lean_object* v___y_3688_; uint8_t v___y_3689_; 
lean_inc_ref(v___x_3687_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveMono___redArg(v___x_3687_, v_a_3658_);
v___y_3688_ = _res.v0;
v___y_3689_ = _res.v1;
}
if (v___y_3689_ == 0)
{
uint8_t v_tag_3690_; 
lean_dec(v___y_3688_);
v_tag_3690_ = 0;
struct lean_results_1 _res = {v___x_3687_, v_tag_3690_};
return _res;
}
else
{
uint8_t v_tag_3691_; 
lean_dec_ref(v___x_3687_);
v_tag_3691_ = 1;
struct lean_results_1 _res = {v___y_3688_, v_tag_3691_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3694_; 
lean_dec(v___y_3679_);
lean_dec(v___y_3675_);
lean_del_object(v___x_3672_);
lean_dec(v_name_3667_);
lean_del_object(v___x_3665_);
lean_dec(v_inlineAttr_x3f_3663_);
v_tag_3694_ = 1;
struct lean_results_1 _res = {v___y_3681_, v_tag_3694_};
return _res;
}
}
else
{
uint8_t v_tag_3695_; 
lean_dec(v___y_3675_);
lean_del_object(v___x_3672_);
lean_dec(v_name_3667_);
lean_del_object(v___x_3665_);
lean_dec(v_inlineAttr_x3f_3663_);
lean_dec_ref(v_value_3661_);
v_tag_3695_ = 1;
struct lean_results_1 _res = {v___y_3679_, v_tag_3695_};
return _res;
}
}
else
{
uint8_t v_tag_3696_; 
lean_del_object(v___x_3672_);
lean_dec_ref(v_params_3669_);
lean_dec(v_name_3667_);
lean_del_object(v___x_3665_);
lean_dec(v_inlineAttr_x3f_3663_);
lean_dec_ref(v_value_3661_);
v_tag_3696_ = 1;
struct lean_results_1 _res = {v___y_3675_, v_tag_3696_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go___boxed(lean_object* v_decl_3700_, lean_object* v_a_3701_, lean_object* v_a_3702_, lean_object* v_a_3703_, lean_object* v_a_3704_, lean_object* v_a_3705_, lean_object* v_a_3706_){
_start:
{
lean_object* v_res_3707_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go(v_decl_3700_, v_a_3701_, v_a_3702_, v_a_3703_, v_a_3704_, v_a_3705_);
v_res_3707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3707_, 0, _res.v0);
}
lean_dec(v_a_3705_);
lean_dec_ref(v_a_3704_);
lean_dec(v_a_3703_);
lean_dec_ref(v_a_3702_);
lean_dec(v_a_3701_);
return v_res_3707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_toMono(lean_object* v_decl_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_){
_start:
{
lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___y_3716_; uint8_t v___y_3717_; 
v___x_3714_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v___x_3715_ = lean_st_mk_ref(v___x_3714_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_Decl_toMono_go(v_decl_3708_, v___x_3715_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_);
v___y_3716_ = _res.v0;
v___y_3717_ = _res.v1;
}
if (v___y_3717_ == 0)
{
lean_object* v___x_3718_; uint8_t v_tag_3719_; 
v___x_3718_ = lean_st_ref_get(v___x_3715_);
lean_dec(v___x_3715_);
lean_dec(v___x_3718_);
v_tag_3719_ = 0;
struct lean_results_1 _res = {v___y_3716_, v_tag_3719_};
return _res;
}
else
{
lean_dec(v___x_3715_);
struct lean_results_1 _res = {v___y_3716_, v___y_3717_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_toMono___boxed(lean_object* v_decl_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_){
_start:
{
lean_object* v_res_3726_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_toMono(v_decl_3720_, v_a_3721_, v_a_3722_, v_a_3723_, v_a_3724_);
v_res_3726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3726_, 0, _res.v0);
}
lean_dec(v_a_3724_);
lean_dec_ref(v_a_3723_);
lean_dec(v_a_3722_);
lean_dec_ref(v_a_3721_);
return v_res_3726_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toMono_spec__0(size_t v_sz_3727_, size_t v_i_3728_, lean_object* v_bs_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_){
_start:
{
uint8_t v___x_3735_; 
v___x_3735_ = lean_usize_dec_lt(v_i_3728_, v_sz_3727_);
if (v___x_3735_ == 0)
{
uint8_t v_tag_3736_; 
v_tag_3736_ = 0;
struct lean_results_1 _res = {v_bs_3729_, v_tag_3736_};
return _res;
}
else
{
lean_object* v_v_3737_; lean_object* v___x_3738_; lean_object* v_bs_x27_3739_; lean_object* v___y_3740_; uint8_t v___y_3741_; 
v_v_3737_ = lean_array_uget(v_bs_3729_, v_i_3728_);
v___x_3738_ = lean_unsigned_to_nat(0u);
v_bs_x27_3739_ = lean_array_uset(v_bs_3729_, v_i_3728_, v___x_3738_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_toMono(v_v_3737_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_);
v___y_3740_ = _res.v0;
v___y_3741_ = _res.v1;
}
if (v___y_3741_ == 0)
{
size_t v___x_3742_; size_t v___x_3743_; lean_object* v___x_3744_; 
v___x_3742_ = ((size_t)1ULL);
v___x_3743_ = lean_usize_add(v_i_3728_, v___x_3742_);
v___x_3744_ = lean_array_uset(v_bs_x27_3739_, v_i_3728_, v___y_3740_);
v_i_3728_ = v___x_3743_;
v_bs_3729_ = v___x_3744_;
goto _start;
}
else
{
uint8_t v_tag_3747_; 
lean_dec_ref(v_bs_x27_3739_);
v_tag_3747_ = 1;
struct lean_results_1 _res = {v___y_3740_, v_tag_3747_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toMono_spec__0___boxed(lean_object* v_sz_3748_, lean_object* v_i_3749_, lean_object* v_bs_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_){
_start:
{
size_t v_sz_boxed_3756_; size_t v_i_boxed_3757_; lean_object* v_res_3758_; 
v_sz_boxed_3756_ = lean_unbox_usize(v_sz_3748_);
lean_dec(v_sz_3748_);
v_i_boxed_3757_ = lean_unbox_usize(v_i_3749_);
lean_dec(v_i_3749_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toMono_spec__0(v_sz_boxed_3756_, v_i_boxed_3757_, v_bs_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_);
v_res_3758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3758_, 0, _res.v0);
}
lean_dec(v___y_3754_);
lean_dec_ref(v___y_3753_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
return v_res_3758_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toMono___lam__0(lean_object* v_x_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_){
_start:
{
size_t v_sz_3765_; size_t v___x_3766_; 
v_sz_3765_ = lean_array_size(v_x_3759_);
v___x_3766_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toMono_spec__0(v_sz_3765_, v___x_3766_, v_x_3759_, v___y_3760_, v___y_3761_, v___y_3762_, v___y_3763_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toMono___lam__0___boxed(lean_object* v_x_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_){
_start:
{
lean_object* v_res_3775_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toMono___lam__0(v_x_3769_, v___y_3770_, v___y_3771_, v___y_3772_, v___y_3773_);
v_res_3775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3775_, 0, _res.v0);
}
lean_dec(v___y_3773_);
lean_dec_ref(v___y_3772_);
lean_dec(v___y_3771_);
lean_dec_ref(v___y_3770_);
return v_res_3775_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3858_; uint8_t v___x_3859_; lean_object* v___x_3860_; 
v___x_3858_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_));
v___x_3859_ = 1;
v___x_3860_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_3858_, v___x_3859_, v___x_3860_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2____boxed(lean_object* v_a_3863_){
_start:
{
lean_object* v_res_3864_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2_();
v_res_3864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3864_, 0, _res.v0);
}
return v_res_3864_;
}
}
lean_object* runtime_initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_NoncomputableAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_MonoTypes(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ToMono(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_NoncomputableAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_MonoTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ToMono_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ToMono_1770774466____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ToMono(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
lean_object* initialize_Lean_Compiler_NoncomputableAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_MonoTypes(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ToMono(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_NoncomputableAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_MonoTypes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ToMono(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ToMono(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ToMono(builtin);
}
#ifdef __cplusplus
}
#endif
