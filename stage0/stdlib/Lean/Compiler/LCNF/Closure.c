// Lean compiler output
// Module: Lean.Compiler.LCNF.Closure
// Imports: public import Lean.Util.ForEachExprWhere public import Lean.Compiler.LCNF.CompilerM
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
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_mod(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Expr_isFVar___boxed(lean_object*);
extern lean_object* l_Lean_ForEachExprWhere_initCache;
lean_object* lean_st_mk_ref(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findParam_x3f___redArg(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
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
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_CodeDecl_fvarId(lean_object*);
size_t lean_array_size(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_markVisited___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_markVisited___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_markVisited(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_markVisited___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__0;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__1 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__2 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__3 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__4 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18_spec__19___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Closure_collectType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_isFVar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Closure_collectType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Closure_collectType___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectParams_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectLetValue_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectCode_spec__11(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectCode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Closure_collectFVar___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Compiler_LCNF_Closure_collectFVar___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Closure_collectFVar___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_Closure_collectFVar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Compiler.LCNF.Closure.collectFVar"};
static const lean_object* l_Lean_Compiler_LCNF_Closure_collectFVar___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Closure_collectFVar___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_Closure_collectFVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Compiler.LCNF.Closure"};
static const lean_object* l_Lean_Compiler_LCNF_Closure_collectFVar___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Closure_collectFVar___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Closure_collectFVar___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Closure_collectFVar___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectLetValue_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectCode_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18_spec__19(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_run_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_run_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Closure_run___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Closure_run___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Closure_run___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Closure_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Closure_run___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_1_, lean_object* v_x_2_){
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
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2___redArg(lean_object* v_i_29_, lean_object* v_source_30_, lean_object* v_target_31_){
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
v_target_38_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2_spec__3___redArg(v_target_31_, v_es_35_);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1___redArg(lean_object* v_data_42_){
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
v___x_50_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2___redArg(v___x_46_, v_data_42_, v___x_49_);
return v___x_50_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___redArg(lean_object* v_a_51_, lean_object* v_x_52_){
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___redArg___boxed(lean_object* v_a_58_, lean_object* v_x_59_){
_start:
{
uint8_t v_res_60_; lean_object* v_r_61_; 
v_res_60_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___redArg(v_a_58_, v_x_59_);
lean_dec(v_x_59_);
lean_dec(v_a_58_);
v_r_61_ = lean_box(v_res_60_);
return v_r_61_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0___redArg(lean_object* v_m_62_, lean_object* v_a_63_, lean_object* v_b_64_){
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
v___x_81_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___redArg(v_a_63_, v_bkt_80_);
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
v_val_95_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1___redArg(v_buckets_x27_88_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_markVisited___redArg(lean_object* v_fvarId_105_, lean_object* v_a_106_){
_start:
{
lean_object* v___x_108_; lean_object* v_visited_109_; lean_object* v_params_110_; lean_object* v_decls_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_122_; 
v___x_108_ = lean_st_ref_take(v_a_106_);
v_visited_109_ = lean_ctor_get(v___x_108_, 0);
v_params_110_ = lean_ctor_get(v___x_108_, 1);
v_decls_111_ = lean_ctor_get(v___x_108_, 2);
v_isSharedCheck_122_ = !lean_is_exclusive(v___x_108_);
if (v_isSharedCheck_122_ == 0)
{
v___x_113_ = v___x_108_;
v_isShared_114_ = v_isSharedCheck_122_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_decls_111_);
lean_inc(v_params_110_);
lean_inc(v_visited_109_);
lean_dec(v___x_108_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_122_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_118_; 
v___x_115_ = lean_box(0);
v___x_116_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0___redArg(v_visited_109_, v_fvarId_105_, v___x_115_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 0, v___x_116_);
v___x_118_ = v___x_113_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_121_; 
v_reuseFailAlloc_121_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_121_, 0, v___x_116_);
lean_ctor_set(v_reuseFailAlloc_121_, 1, v_params_110_);
lean_ctor_set(v_reuseFailAlloc_121_, 2, v_decls_111_);
v___x_118_ = v_reuseFailAlloc_121_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
lean_object* v___x_119_; uint8_t v_tag_120_; 
v___x_119_ = lean_st_ref_put(v_a_106_, v___x_118_);
v_tag_120_ = 0;
struct lean_results_1 _res = {v___x_115_, v_tag_120_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_markVisited___redArg___boxed(lean_object* v_fvarId_123_, lean_object* v_a_124_, lean_object* v_a_125_){
_start:
{
lean_object* v_res_126_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_markVisited___redArg(v_fvarId_123_, v_a_124_);
v_res_126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_126_, 0, _res.v0);
}
lean_dec(v_a_124_);
return v_res_126_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_markVisited(lean_object* v_fvarId_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_){
_start:
{
return l_Lean_Compiler_LCNF_Closure_markVisited___redArg(v_fvarId_127_, v_a_129_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_markVisited___boxed(lean_object* v_fvarId_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_markVisited(v_fvarId_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0(lean_object* v_00_u03b2_146_, lean_object* v_m_147_, lean_object* v_a_148_, lean_object* v_b_149_){
_start:
{
lean_object* v___x_150_; 
v___x_150_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0___redArg(v_m_147_, v_a_148_, v_b_149_);
return v___x_150_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0(lean_object* v_00_u03b2_151_, lean_object* v_a_152_, lean_object* v_x_153_){
_start:
{
uint8_t v___x_154_; 
v___x_154_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___redArg(v_a_152_, v_x_153_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___boxed(lean_object* v_00_u03b2_155_, lean_object* v_a_156_, lean_object* v_x_157_){
_start:
{
uint8_t v_res_158_; lean_object* v_r_159_; 
v_res_158_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0(v_00_u03b2_155_, v_a_156_, v_x_157_);
lean_dec(v_x_157_);
lean_dec(v_a_156_);
v_r_159_ = lean_box(v_res_158_);
return v_r_159_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1(lean_object* v_00_u03b2_160_, lean_object* v_data_161_){
_start:
{
lean_object* v___x_162_; 
v___x_162_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1___redArg(v_data_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_163_, lean_object* v_i_164_, lean_object* v_source_165_, lean_object* v_target_166_){
_start:
{
lean_object* v___x_167_; 
v___x_167_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2___redArg(v_i_164_, v_source_165_, v_target_166_);
return v___x_167_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_168_, lean_object* v_x_169_, lean_object* v_x_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__1_spec__2_spec__3___redArg(v_x_169_, v_x_170_);
return v___x_171_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__0(void){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = l_instMonadEIO___redArg();
return v___x_172_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5(lean_object* v_msg_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v_toApplicative_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_250_; 
v___x_185_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__0);
v___x_186_ = l_StateRefT_x27_instMonad___redArg(v___x_185_);
v_toApplicative_187_ = lean_ctor_get(v___x_186_, 0);
v_isSharedCheck_250_ = !lean_is_exclusive(v___x_186_);
if (v_isSharedCheck_250_ == 0)
{
lean_object* v_unused_251_; 
v_unused_251_ = lean_ctor_get(v___x_186_, 1);
lean_dec(v_unused_251_);
v___x_189_ = v___x_186_;
v_isShared_190_ = v_isSharedCheck_250_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_toApplicative_187_);
lean_dec(v___x_186_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_250_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v_toFunctor_191_; lean_object* v_toSeq_192_; lean_object* v_toSeqLeft_193_; lean_object* v_toSeqRight_194_; lean_object* v___x_196_; uint8_t v_isShared_197_; uint8_t v_isSharedCheck_248_; 
v_toFunctor_191_ = lean_ctor_get(v_toApplicative_187_, 0);
v_toSeq_192_ = lean_ctor_get(v_toApplicative_187_, 2);
v_toSeqLeft_193_ = lean_ctor_get(v_toApplicative_187_, 3);
v_toSeqRight_194_ = lean_ctor_get(v_toApplicative_187_, 4);
v_isSharedCheck_248_ = !lean_is_exclusive(v_toApplicative_187_);
if (v_isSharedCheck_248_ == 0)
{
lean_object* v_unused_249_; 
v_unused_249_ = lean_ctor_get(v_toApplicative_187_, 1);
lean_dec(v_unused_249_);
v___x_196_ = v_toApplicative_187_;
v_isShared_197_ = v_isSharedCheck_248_;
goto v_resetjp_195_;
}
else
{
lean_inc(v_toSeqRight_194_);
lean_inc(v_toSeqLeft_193_);
lean_inc(v_toSeq_192_);
lean_inc(v_toFunctor_191_);
lean_dec(v_toApplicative_187_);
v___x_196_ = lean_box(0);
v_isShared_197_ = v_isSharedCheck_248_;
goto v_resetjp_195_;
}
v_resetjp_195_:
{
lean_object* v___f_198_; lean_object* v___f_199_; lean_object* v___f_200_; lean_object* v___f_201_; lean_object* v___x_202_; lean_object* v___f_203_; lean_object* v___f_204_; lean_object* v___f_205_; lean_object* v___x_207_; 
v___f_198_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__1));
v___f_199_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__2));
lean_inc_ref(v_toFunctor_191_);
v___f_200_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_200_, 0, v_toFunctor_191_);
v___f_201_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_201_, 0, v_toFunctor_191_);
v___x_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_202_, 0, v___f_200_);
lean_ctor_set(v___x_202_, 1, v___f_201_);
v___f_203_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_203_, 0, v_toSeqRight_194_);
v___f_204_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_204_, 0, v_toSeqLeft_193_);
v___f_205_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_205_, 0, v_toSeq_192_);
if (v_isShared_197_ == 0)
{
lean_ctor_set(v___x_196_, 4, v___f_203_);
lean_ctor_set(v___x_196_, 3, v___f_204_);
lean_ctor_set(v___x_196_, 2, v___f_205_);
lean_ctor_set(v___x_196_, 1, v___f_198_);
lean_ctor_set(v___x_196_, 0, v___x_202_);
v___x_207_ = v___x_196_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v___x_202_);
lean_ctor_set(v_reuseFailAlloc_247_, 1, v___f_198_);
lean_ctor_set(v_reuseFailAlloc_247_, 2, v___f_205_);
lean_ctor_set(v_reuseFailAlloc_247_, 3, v___f_204_);
lean_ctor_set(v_reuseFailAlloc_247_, 4, v___f_203_);
v___x_207_ = v_reuseFailAlloc_247_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
lean_object* v___x_209_; 
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 1, v___f_199_);
lean_ctor_set(v___x_189_, 0, v___x_207_);
v___x_209_ = v___x_189_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_207_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___f_199_);
v___x_209_ = v_reuseFailAlloc_246_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_210_; lean_object* v_toApplicative_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_244_; 
v___x_210_ = l_StateRefT_x27_instMonad___redArg(v___x_209_);
v_toApplicative_211_ = lean_ctor_get(v___x_210_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v___x_210_);
if (v_isSharedCheck_244_ == 0)
{
lean_object* v_unused_245_; 
v_unused_245_ = lean_ctor_get(v___x_210_, 1);
lean_dec(v_unused_245_);
v___x_213_ = v___x_210_;
v_isShared_214_ = v_isSharedCheck_244_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_toApplicative_211_);
lean_dec(v___x_210_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_244_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v_toFunctor_215_; lean_object* v_toSeq_216_; lean_object* v_toSeqLeft_217_; lean_object* v_toSeqRight_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_242_; 
v_toFunctor_215_ = lean_ctor_get(v_toApplicative_211_, 0);
v_toSeq_216_ = lean_ctor_get(v_toApplicative_211_, 2);
v_toSeqLeft_217_ = lean_ctor_get(v_toApplicative_211_, 3);
v_toSeqRight_218_ = lean_ctor_get(v_toApplicative_211_, 4);
v_isSharedCheck_242_ = !lean_is_exclusive(v_toApplicative_211_);
if (v_isSharedCheck_242_ == 0)
{
lean_object* v_unused_243_; 
v_unused_243_ = lean_ctor_get(v_toApplicative_211_, 1);
lean_dec(v_unused_243_);
v___x_220_ = v_toApplicative_211_;
v_isShared_221_ = v_isSharedCheck_242_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_toSeqRight_218_);
lean_inc(v_toSeqLeft_217_);
lean_inc(v_toSeq_216_);
lean_inc(v_toFunctor_215_);
lean_dec(v_toApplicative_211_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_242_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___f_222_; lean_object* v___f_223_; lean_object* v___f_224_; lean_object* v___f_225_; lean_object* v___x_226_; lean_object* v___f_227_; lean_object* v___f_228_; lean_object* v___f_229_; lean_object* v___x_231_; 
v___f_222_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__3));
v___f_223_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___closed__4));
lean_inc_ref(v_toFunctor_215_);
v___f_224_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_224_, 0, v_toFunctor_215_);
v___f_225_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_225_, 0, v_toFunctor_215_);
v___x_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_226_, 0, v___f_224_);
lean_ctor_set(v___x_226_, 1, v___f_225_);
v___f_227_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_227_, 0, v_toSeqRight_218_);
v___f_228_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_228_, 0, v_toSeqLeft_217_);
v___f_229_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_229_, 0, v_toSeq_216_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 4, v___f_227_);
lean_ctor_set(v___x_220_, 3, v___f_228_);
lean_ctor_set(v___x_220_, 2, v___f_229_);
lean_ctor_set(v___x_220_, 1, v___f_222_);
lean_ctor_set(v___x_220_, 0, v___x_226_);
v___x_231_ = v___x_220_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_226_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v___f_222_);
lean_ctor_set(v_reuseFailAlloc_241_, 2, v___f_229_);
lean_ctor_set(v_reuseFailAlloc_241_, 3, v___f_228_);
lean_ctor_set(v_reuseFailAlloc_241_, 4, v___f_227_);
v___x_231_ = v_reuseFailAlloc_241_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
lean_object* v___x_233_; 
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 1, v___f_223_);
lean_ctor_set(v___x_213_, 0, v___x_231_);
v___x_233_ = v___x_213_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_231_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v___f_223_);
v___x_233_ = v_reuseFailAlloc_240_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___f_237_; lean_object* v___x_17188__overap_238_; lean_object* v___x_239_; 
v___x_234_ = l_StateRefT_x27_instMonad___redArg(v___x_233_);
v___x_235_ = lean_box(0);
v___x_236_ = l_instInhabitedOfMonad___redArg(v___x_234_, v___x_235_);
v___f_237_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_237_, 0, v___x_236_);
v___x_17188__overap_238_ = lean_panic_fn_borrowed(v___f_237_, v_msg_177_);
lean_dec_ref(v___f_237_);
lean_inc(v___y_183_);
lean_inc_ref(v___y_182_);
lean_inc(v___y_181_);
lean_inc_ref(v___y_180_);
lean_inc(v___y_179_);
lean_inc_ref(v___y_178_);
v___x_239_ = lean_apply_7(v___x_17188__overap_238_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_239_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_239_);
lean_dec_ref(v___x_239_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5___boxed(lean_object* v_msg_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v_res_260_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5(v_msg_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
v_res_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_260_, 0, _res.v0);
}
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
lean_dec(v___y_256_);
lean_dec_ref(v___y_255_);
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
return v_res_260_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___redArg(lean_object* v_a_261_, lean_object* v_x_262_){
_start:
{
if (!lean_is_scalar(v_x_262_))
{
lean_object* v_key_264_; lean_object* v_tail_265_; uint8_t v___x_266_; 
v_key_264_ = lean_ctor_get(v_x_262_, 0);
v_tail_265_ = lean_ctor_get(v_x_262_, 2);
v___x_266_ = lean_expr_eqv(v_key_264_, v_a_261_);
if (v___x_266_ == 0)
{
v_x_262_ = v_tail_265_;
goto _start;
}
else
{
return v___x_266_;
}
}
else
{
uint8_t v___x_263_; 
v___x_263_ = 0;
return v___x_263_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___redArg___boxed(lean_object* v_a_268_, lean_object* v_x_269_){
_start:
{
uint8_t v_res_270_; lean_object* v_r_271_; 
v_res_270_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___redArg(v_a_268_, v_x_269_);
lean_dec(v_x_269_);
lean_dec_ref(v_a_268_);
v_r_271_ = lean_box(v_res_270_);
return v_r_271_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14___redArg(lean_object* v_m_272_, lean_object* v_a_273_){
_start:
{
lean_object* v_buckets_274_; lean_object* v___x_275_; uint64_t v___x_276_; uint64_t v___x_277_; uint64_t v___x_278_; uint64_t v_fold_279_; uint64_t v___x_280_; uint64_t v___x_281_; uint64_t v___x_282_; size_t v___x_283_; size_t v___x_284_; size_t v___x_285_; size_t v___x_286_; size_t v___x_287_; lean_object* v___x_288_; uint8_t v___x_289_; 
v_buckets_274_ = lean_ctor_get(v_m_272_, 1);
v___x_275_ = lean_array_get_size(v_buckets_274_);
v___x_276_ = l_Lean_Expr_hash(v_a_273_);
v___x_277_ = 32ULL;
v___x_278_ = lean_uint64_shift_right(v___x_276_, v___x_277_);
v_fold_279_ = lean_uint64_xor(v___x_276_, v___x_278_);
v___x_280_ = 16ULL;
v___x_281_ = lean_uint64_shift_right(v_fold_279_, v___x_280_);
v___x_282_ = lean_uint64_xor(v_fold_279_, v___x_281_);
v___x_283_ = lean_uint64_to_usize(v___x_282_);
v___x_284_ = lean_usize_of_nat(v___x_275_);
v___x_285_ = ((size_t)1ULL);
v___x_286_ = lean_usize_sub(v___x_284_, v___x_285_);
v___x_287_ = lean_usize_land(v___x_283_, v___x_286_);
v___x_288_ = lean_array_uget_borrowed(v_buckets_274_, v___x_287_);
v___x_289_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___redArg(v_a_273_, v___x_288_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14___redArg___boxed(lean_object* v_m_290_, lean_object* v_a_291_){
_start:
{
uint8_t v_res_292_; lean_object* v_r_293_; 
v_res_292_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14___redArg(v_m_290_, v_a_291_);
lean_dec_ref(v_a_291_);
lean_dec_ref(v_m_290_);
v_r_293_ = lean_box(v_res_292_);
return v_r_293_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18_spec__19___redArg(lean_object* v_x_294_, lean_object* v_x_295_){
_start:
{
if (!lean_is_scalar(v_x_295_))
{
lean_object* v_key_296_; lean_object* v_value_297_; lean_object* v_tail_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_321_; 
v_key_296_ = lean_ctor_get(v_x_295_, 0);
v_value_297_ = lean_ctor_get(v_x_295_, 1);
v_tail_298_ = lean_ctor_get(v_x_295_, 2);
v_isSharedCheck_321_ = !lean_is_exclusive(v_x_295_);
if (v_isSharedCheck_321_ == 0)
{
v___x_300_ = v_x_295_;
v_isShared_301_ = v_isSharedCheck_321_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_tail_298_);
lean_inc(v_value_297_);
lean_inc(v_key_296_);
lean_dec(v_x_295_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_321_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; uint64_t v___x_305_; uint64_t v_fold_306_; uint64_t v___x_307_; uint64_t v___x_308_; uint64_t v___x_309_; size_t v___x_310_; size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; lean_object* v___x_315_; lean_object* v___x_317_; 
v___x_302_ = lean_array_get_size(v_x_294_);
v___x_303_ = l_Lean_Expr_hash(v_key_296_);
v___x_304_ = 32ULL;
v___x_305_ = lean_uint64_shift_right(v___x_303_, v___x_304_);
v_fold_306_ = lean_uint64_xor(v___x_303_, v___x_305_);
v___x_307_ = 16ULL;
v___x_308_ = lean_uint64_shift_right(v_fold_306_, v___x_307_);
v___x_309_ = lean_uint64_xor(v_fold_306_, v___x_308_);
v___x_310_ = lean_uint64_to_usize(v___x_309_);
v___x_311_ = lean_usize_of_nat(v___x_302_);
v___x_312_ = ((size_t)1ULL);
v___x_313_ = lean_usize_sub(v___x_311_, v___x_312_);
v___x_314_ = lean_usize_land(v___x_310_, v___x_313_);
v___x_315_ = lean_array_uget_borrowed(v_x_294_, v___x_314_);
lean_inc(v___x_315_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 2, v___x_315_);
v___x_317_ = v___x_300_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_key_296_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v_value_297_);
lean_ctor_set(v_reuseFailAlloc_320_, 2, v___x_315_);
v___x_317_ = v_reuseFailAlloc_320_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; 
v___x_318_ = lean_array_uset(v_x_294_, v___x_314_, v___x_317_);
v_x_294_ = v___x_318_;
v_x_295_ = v_tail_298_;
goto _start;
}
}
}
else
{
return v_x_294_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18___redArg(lean_object* v_i_322_, lean_object* v_source_323_, lean_object* v_target_324_){
_start:
{
lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_325_ = lean_array_get_size(v_source_323_);
v___x_326_ = lean_nat_dec_lt(v_i_322_, v___x_325_);
if (v___x_326_ == 0)
{
lean_dec_ref(v_source_323_);
lean_dec(v_i_322_);
return v_target_324_;
}
else
{
lean_object* v_xs_327_; lean_object* v_es_328_; lean_object* v___x_329_; lean_object* v_source_330_; lean_object* v_target_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v_xs_327_ = lean_ensure_exclusive_array(v_source_323_);
v_es_328_ = lean_array_fget_borrowed(v_xs_327_, v_i_322_);
v___x_329_ = lean_box(0);
v_source_330_ = lean_array_fset_exclusive_no_dec(v_xs_327_, v_i_322_, v___x_329_);
v_target_331_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18_spec__19___redArg(v_target_324_, v_es_328_);
v___x_332_ = lean_unsigned_to_nat(1u);
v___x_333_ = lean_nat_add(v_i_322_, v___x_332_);
lean_dec(v_i_322_);
v_i_322_ = v___x_333_;
v_source_323_ = v_source_330_;
v_target_324_ = v_target_331_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17___redArg(lean_object* v_data_335_){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v_nbuckets_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_336_ = lean_array_get_size(v_data_335_);
v___x_337_ = lean_unsigned_to_nat(2u);
v_nbuckets_338_ = lean_nat_mul(v___x_336_, v___x_337_);
v___x_339_ = lean_unsigned_to_nat(0u);
v___x_340_ = lean_box(0);
v___x_341_ = lean_mk_array(v_nbuckets_338_, v___x_340_);
v___x_342_ = lean_array_propagate_mark(v_data_335_, v___x_341_);
v___x_343_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18___redArg(v___x_339_, v_data_335_, v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15___redArg(lean_object* v_m_344_, lean_object* v_a_345_, lean_object* v_b_346_){
_start:
{
lean_object* v_size_347_; lean_object* v_buckets_348_; lean_object* v___x_349_; uint64_t v___x_350_; uint64_t v___x_351_; uint64_t v___x_352_; uint64_t v_fold_353_; uint64_t v___x_354_; uint64_t v___x_355_; uint64_t v___x_356_; size_t v___x_357_; size_t v___x_358_; size_t v___x_359_; size_t v___x_360_; size_t v___x_361_; lean_object* v_bkt_362_; uint8_t v___x_363_; 
v_size_347_ = lean_ctor_get(v_m_344_, 0);
v_buckets_348_ = lean_ctor_get(v_m_344_, 1);
v___x_349_ = lean_array_get_size(v_buckets_348_);
v___x_350_ = l_Lean_Expr_hash(v_a_345_);
v___x_351_ = 32ULL;
v___x_352_ = lean_uint64_shift_right(v___x_350_, v___x_351_);
v_fold_353_ = lean_uint64_xor(v___x_350_, v___x_352_);
v___x_354_ = 16ULL;
v___x_355_ = lean_uint64_shift_right(v_fold_353_, v___x_354_);
v___x_356_ = lean_uint64_xor(v_fold_353_, v___x_355_);
v___x_357_ = lean_uint64_to_usize(v___x_356_);
v___x_358_ = lean_usize_of_nat(v___x_349_);
v___x_359_ = ((size_t)1ULL);
v___x_360_ = lean_usize_sub(v___x_358_, v___x_359_);
v___x_361_ = lean_usize_land(v___x_357_, v___x_360_);
v_bkt_362_ = lean_array_uget_borrowed(v_buckets_348_, v___x_361_);
v___x_363_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___redArg(v_a_345_, v_bkt_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_384_; 
lean_inc_ref(v_buckets_348_);
lean_inc(v_size_347_);
v_isSharedCheck_384_ = !lean_is_exclusive(v_m_344_);
if (v_isSharedCheck_384_ == 0)
{
lean_object* v_unused_385_; lean_object* v_unused_386_; 
v_unused_385_ = lean_ctor_get(v_m_344_, 1);
lean_dec(v_unused_385_);
v_unused_386_ = lean_ctor_get(v_m_344_, 0);
lean_dec(v_unused_386_);
v___x_365_ = v_m_344_;
v_isShared_366_ = v_isSharedCheck_384_;
goto v_resetjp_364_;
}
else
{
lean_dec(v_m_344_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_384_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v___x_367_; lean_object* v_size_x27_368_; lean_object* v___x_369_; lean_object* v_buckets_x27_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_367_ = lean_unsigned_to_nat(1u);
v_size_x27_368_ = lean_nat_add(v_size_347_, v___x_367_);
lean_dec(v_size_347_);
lean_inc(v_bkt_362_);
v___x_369_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_369_, 0, v_a_345_);
lean_ctor_set(v___x_369_, 1, v_b_346_);
lean_ctor_set(v___x_369_, 2, v_bkt_362_);
v_buckets_x27_370_ = lean_array_uset(v_buckets_348_, v___x_361_, v___x_369_);
v___x_371_ = lean_unsigned_to_nat(4u);
v___x_372_ = lean_nat_mul(v_size_x27_368_, v___x_371_);
v___x_373_ = lean_unsigned_to_nat(3u);
v___x_374_ = lean_nat_div(v___x_372_, v___x_373_);
lean_dec(v___x_372_);
v___x_375_ = lean_array_get_size(v_buckets_x27_370_);
v___x_376_ = lean_nat_dec_le(v___x_374_, v___x_375_);
lean_dec(v___x_374_);
if (v___x_376_ == 0)
{
lean_object* v_val_377_; lean_object* v___x_379_; 
v_val_377_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17___redArg(v_buckets_x27_370_);
if (v_isShared_366_ == 0)
{
lean_ctor_set(v___x_365_, 1, v_val_377_);
lean_ctor_set(v___x_365_, 0, v_size_x27_368_);
v___x_379_ = v___x_365_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_size_x27_368_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v_val_377_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
return v___x_379_;
}
}
else
{
lean_object* v___x_382_; 
if (v_isShared_366_ == 0)
{
lean_ctor_set(v___x_365_, 1, v_buckets_x27_370_);
lean_ctor_set(v___x_365_, 0, v_size_x27_368_);
v___x_382_ = v___x_365_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_size_x27_368_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v_buckets_x27_370_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
}
}
}
}
else
{
lean_dec(v_b_346_);
lean_dec_ref(v_a_345_);
return v_m_344_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10___redArg(lean_object* v_e_387_, lean_object* v_a_388_){
_start:
{
lean_object* v___x_390_; lean_object* v_checked_391_; uint8_t v___x_392_; 
v___x_390_ = lean_st_ref_get(v_a_388_);
v_checked_391_ = lean_ctor_get(v___x_390_, 1);
lean_inc_ref(v_checked_391_);
lean_dec(v___x_390_);
v___x_392_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14___redArg(v_checked_391_, v_e_387_);
lean_dec_ref(v_checked_391_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; lean_object* v_visited_394_; lean_object* v_checked_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_407_; 
v___x_393_ = lean_st_ref_take(v_a_388_);
v_visited_394_ = lean_ctor_get(v___x_393_, 0);
v_checked_395_ = lean_ctor_get(v___x_393_, 1);
v_isSharedCheck_407_ = !lean_is_exclusive(v___x_393_);
if (v_isSharedCheck_407_ == 0)
{
v___x_397_ = v___x_393_;
v_isShared_398_ = v_isSharedCheck_407_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_checked_395_);
lean_inc(v_visited_394_);
lean_dec(v___x_393_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_407_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_402_; 
v___x_399_ = lean_box(0);
v___x_400_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15___redArg(v_checked_395_, v_e_387_, v___x_399_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 1, v___x_400_);
v___x_402_ = v___x_397_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v_visited_394_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v___x_400_);
v___x_402_ = v_reuseFailAlloc_406_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
lean_object* v___x_403_; uint8_t v_tag_404_; lean_object* v___x_405_; 
v___x_403_ = lean_st_ref_put(v_a_388_, v___x_402_);
v_tag_404_ = 0;
v___x_405_ = lean_box(v___x_392_);
struct lean_results_1 _res = {v___x_405_, v_tag_404_};
return _res;
}
}
}
else
{
uint8_t v_tag_408_; lean_object* v___x_409_; 
lean_dec_ref(v_e_387_);
v_tag_408_ = 0;
v___x_409_ = lean_box(v___x_392_);
struct lean_results_1 _res = {v___x_409_, v_tag_408_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10___redArg___boxed(lean_object* v_e_410_, lean_object* v_a_411_, lean_object* v___y_412_){
_start:
{
lean_object* v_res_413_; 
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10___redArg(v_e_410_, v_a_411_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
lean_dec(v_a_411_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9___redArg(lean_object* v_e_414_, lean_object* v_a_415_){
_start:
{
lean_object* v___x_417_; lean_object* v_visited_418_; size_t v___x_419_; size_t v___x_420_; size_t v___x_421_; lean_object* v___x_422_; size_t v___x_423_; uint8_t v___x_424_; 
v___x_417_ = lean_st_ref_get(v_a_415_);
v_visited_418_ = lean_ctor_get(v___x_417_, 0);
lean_inc_ref(v_visited_418_);
lean_dec(v___x_417_);
v___x_419_ = lean_ptr_addr(v_e_414_);
v___x_420_ = ((size_t)8191ULL);
v___x_421_ = lean_usize_mod(v___x_419_, v___x_420_);
v___x_422_ = lean_array_uget(v_visited_418_, v___x_421_);
lean_dec_ref(v_visited_418_);
v___x_423_ = lean_ptr_addr(v___x_422_);
lean_dec(v___x_422_);
v___x_424_ = lean_usize_dec_eq(v___x_423_, v___x_419_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; lean_object* v_visited_426_; lean_object* v_checked_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_438_; 
v___x_425_ = lean_st_ref_take(v_a_415_);
v_visited_426_ = lean_ctor_get(v___x_425_, 0);
v_checked_427_ = lean_ctor_get(v___x_425_, 1);
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_438_ == 0)
{
v___x_429_ = v___x_425_;
v_isShared_430_ = v_isSharedCheck_438_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_checked_427_);
lean_inc(v_visited_426_);
lean_dec(v___x_425_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_438_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
lean_object* v___x_431_; lean_object* v___x_433_; 
v___x_431_ = lean_array_uset(v_visited_426_, v___x_421_, v_e_414_);
if (v_isShared_430_ == 0)
{
lean_ctor_set(v___x_429_, 0, v___x_431_);
v___x_433_ = v___x_429_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v_checked_427_);
v___x_433_ = v_reuseFailAlloc_437_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
lean_object* v___x_434_; uint8_t v_tag_435_; lean_object* v___x_436_; 
v___x_434_ = lean_st_ref_put(v_a_415_, v___x_433_);
v_tag_435_ = 0;
v___x_436_ = lean_box(v___x_424_);
struct lean_results_1 _res = {v___x_436_, v_tag_435_};
return _res;
}
}
}
else
{
uint8_t v_tag_439_; lean_object* v___x_440_; 
lean_dec_ref(v_e_414_);
v_tag_439_ = 0;
v___x_440_ = lean_box(v___x_424_);
struct lean_results_1 _res = {v___x_440_, v_tag_439_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9___redArg___boxed(lean_object* v_e_441_, lean_object* v_a_442_, lean_object* v___y_443_){
_start:
{
lean_object* v_res_444_; 
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9___redArg(v_e_441_, v_a_442_);
v_res_444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_444_, 0, _res.v0);
}
lean_dec(v_a_442_);
return v_res_444_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4(lean_object* v_p_445_, lean_object* v_f_446_, uint8_t v_stopWhenVisited_447_, lean_object* v_e_448_, lean_object* v_a_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v___y_458_; lean_object* v___y_459_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; lean_object* v___y_463_; lean_object* v_d_464_; lean_object* v_b_465_; lean_object* v___y_466_; lean_object* v___y_472_; lean_object* v___y_473_; lean_object* v___y_474_; lean_object* v___y_475_; lean_object* v___y_476_; lean_object* v___y_477_; lean_object* v___y_478_; lean_object* v___y_506_; uint8_t v___y_507_; 
lean_inc_ref(v_e_448_);
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9___redArg(v_e_448_, v_a_449_);
v___y_506_ = _res.v0;
v___y_507_ = _res.v1;
}
if (v___y_507_ == 0)
{
uint8_t v___x_508_; 
v___x_508_ = lean_unbox(v___y_506_);
lean_dec(v___y_506_);
if (v___x_508_ == 0)
{
lean_object* v___x_509_; uint8_t v___x_510_; 
lean_inc_ref(v_p_445_);
lean_inc_ref(v_e_448_);
v___x_509_ = lean_apply_1(v_p_445_, v_e_448_);
v___x_510_ = lean_unbox(v___x_509_);
if (v___x_510_ == 0)
{
v___y_472_ = v_a_449_;
v___y_473_ = v___y_450_;
v___y_474_ = v___y_451_;
v___y_475_ = v___y_452_;
v___y_476_ = v___y_453_;
v___y_477_ = v___y_454_;
v___y_478_ = v___y_455_;
goto v___jp_471_;
}
else
{
lean_object* v___y_511_; uint8_t v___y_512_; 
lean_inc_ref(v_e_448_);
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10___redArg(v_e_448_, v_a_449_);
v___y_511_ = _res.v0;
v___y_512_ = _res.v1;
}
if (v___y_512_ == 0)
{
uint8_t v___x_513_; 
v___x_513_ = lean_unbox(v___y_511_);
lean_dec(v___y_511_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; 
lean_inc_ref(v_f_446_);
lean_inc(v___y_455_);
lean_inc_ref(v___y_454_);
lean_inc(v___y_453_);
lean_inc_ref(v___y_452_);
lean_inc(v___y_451_);
lean_inc_ref(v___y_450_);
lean_inc_ref(v_e_448_);
v___x_514_ = lean_apply_8(v_f_446_, v_e_448_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, lean_box(0));
if (lean_ptr_tag(v___x_514_) == 0)
{
lean_dec_ref_known(v___x_514_, 1);
if (v_stopWhenVisited_447_ == 0)
{
v___y_472_ = v_a_449_;
v___y_473_ = v___y_450_;
v___y_474_ = v___y_451_;
v___y_475_ = v___y_452_;
v___y_476_ = v___y_453_;
v___y_477_ = v___y_454_;
v___y_478_ = v___y_455_;
goto v___jp_471_;
}
else
{
lean_object* v___x_515_; uint8_t v_tag_516_; 
lean_dec_ref(v_e_448_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
v___x_515_ = lean_box(0);
v_tag_516_ = 0;
struct lean_results_1 _res = {v___x_515_, v_tag_516_};
return _res;
}
}
else
{
lean_dec_ref(v_e_448_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_514_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_514_);
lean_dec_ref(v___x_514_);
return _res;
}
}
else
{
v___y_472_ = v_a_449_;
v___y_473_ = v___y_450_;
v___y_474_ = v___y_451_;
v___y_475_ = v___y_452_;
v___y_476_ = v___y_453_;
v___y_477_ = v___y_454_;
v___y_478_ = v___y_455_;
goto v___jp_471_;
}
}
else
{
uint8_t v_tag_517_; 
lean_dec_ref(v_e_448_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
v_tag_517_ = 1;
struct lean_results_1 _res = {v___y_511_, v_tag_517_};
return _res;
}
}
}
else
{
lean_object* v___x_518_; uint8_t v_tag_519_; 
lean_dec_ref(v_e_448_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
v___x_518_ = lean_box(0);
v_tag_519_ = 0;
struct lean_results_1 _res = {v___x_518_, v_tag_519_};
return _res;
}
}
else
{
uint8_t v_tag_520_; 
lean_dec_ref(v_e_448_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
v_tag_520_ = 1;
struct lean_results_1 _res = {v___y_506_, v_tag_520_};
return _res;
}
v___jp_457_:
{
lean_object* v___y_467_; uint8_t v___y_468_; 
lean_inc_ref(v_f_446_);
lean_inc_ref(v_p_445_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4(v_p_445_, v_f_446_, v_stopWhenVisited_447_, v_d_464_, v___y_466_, v___y_462_, v___y_459_, v___y_461_, v___y_460_, v___y_463_, v___y_458_);
v___y_467_ = _res.v0;
v___y_468_ = _res.v1;
}
if (v___y_468_ == 0)
{
lean_dec(v___y_467_);
v_e_448_ = v_b_465_;
v_a_449_ = v___y_466_;
v___y_450_ = v___y_462_;
v___y_451_ = v___y_459_;
v___y_452_ = v___y_461_;
v___y_453_ = v___y_460_;
v___y_454_ = v___y_463_;
v___y_455_ = v___y_458_;
goto _start;
}
else
{
lean_dec_ref(v_b_465_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
struct lean_results_1 _res = {v___y_467_, v___y_468_};
return _res;
}
}
v___jp_471_:
{
switch(lean_ptr_tag(v_e_448_))
{
case 7:
{
lean_object* v_binderType_479_; lean_object* v_body_480_; 
v_binderType_479_ = lean_ctor_get(v_e_448_, 1);
lean_inc_ref(v_binderType_479_);
v_body_480_ = lean_ctor_get(v_e_448_, 2);
lean_inc_ref(v_body_480_);
lean_dec_ref_known(v_e_448_, 3);
v___y_458_ = v___y_478_;
v___y_459_ = v___y_474_;
v___y_460_ = v___y_476_;
v___y_461_ = v___y_475_;
v___y_462_ = v___y_473_;
v___y_463_ = v___y_477_;
v_d_464_ = v_binderType_479_;
v_b_465_ = v_body_480_;
v___y_466_ = v___y_472_;
goto v___jp_457_;
}
case 6:
{
lean_object* v_binderType_481_; lean_object* v_body_482_; 
v_binderType_481_ = lean_ctor_get(v_e_448_, 1);
lean_inc_ref(v_binderType_481_);
v_body_482_ = lean_ctor_get(v_e_448_, 2);
lean_inc_ref(v_body_482_);
lean_dec_ref_known(v_e_448_, 3);
v___y_458_ = v___y_478_;
v___y_459_ = v___y_474_;
v___y_460_ = v___y_476_;
v___y_461_ = v___y_475_;
v___y_462_ = v___y_473_;
v___y_463_ = v___y_477_;
v_d_464_ = v_binderType_481_;
v_b_465_ = v_body_482_;
v___y_466_ = v___y_472_;
goto v___jp_457_;
}
case 8:
{
lean_object* v_type_483_; lean_object* v_value_484_; lean_object* v_body_485_; lean_object* v___y_486_; uint8_t v___y_487_; 
v_type_483_ = lean_ctor_get(v_e_448_, 1);
lean_inc_ref(v_type_483_);
v_value_484_ = lean_ctor_get(v_e_448_, 2);
lean_inc_ref(v_value_484_);
v_body_485_ = lean_ctor_get(v_e_448_, 3);
lean_inc_ref(v_body_485_);
lean_dec_ref_known(v_e_448_, 4);
lean_inc_ref(v_f_446_);
lean_inc_ref(v_p_445_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4(v_p_445_, v_f_446_, v_stopWhenVisited_447_, v_type_483_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
if (v___y_487_ == 0)
{
lean_object* v___y_488_; uint8_t v___y_489_; 
lean_dec(v___y_486_);
lean_inc_ref(v_f_446_);
lean_inc_ref(v_p_445_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4(v_p_445_, v_f_446_, v_stopWhenVisited_447_, v_value_484_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_);
v___y_488_ = _res.v0;
v___y_489_ = _res.v1;
}
if (v___y_489_ == 0)
{
lean_dec(v___y_488_);
v_e_448_ = v_body_485_;
v_a_449_ = v___y_472_;
v___y_450_ = v___y_473_;
v___y_451_ = v___y_474_;
v___y_452_ = v___y_475_;
v___y_453_ = v___y_476_;
v___y_454_ = v___y_477_;
v___y_455_ = v___y_478_;
goto _start;
}
else
{
lean_dec_ref(v_body_485_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
struct lean_results_1 _res = {v___y_488_, v___y_489_};
return _res;
}
}
else
{
lean_dec_ref(v_body_485_);
lean_dec_ref(v_value_484_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
struct lean_results_1 _res = {v___y_486_, v___y_487_};
return _res;
}
}
case 5:
{
lean_object* v_fn_492_; lean_object* v_arg_493_; lean_object* v___y_494_; uint8_t v___y_495_; 
v_fn_492_ = lean_ctor_get(v_e_448_, 0);
lean_inc_ref(v_fn_492_);
v_arg_493_ = lean_ctor_get(v_e_448_, 1);
lean_inc_ref(v_arg_493_);
lean_dec_ref_known(v_e_448_, 2);
lean_inc_ref(v_f_446_);
lean_inc_ref(v_p_445_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4(v_p_445_, v_f_446_, v_stopWhenVisited_447_, v_fn_492_, v___y_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
lean_dec(v___y_494_);
v_e_448_ = v_arg_493_;
v_a_449_ = v___y_472_;
v___y_450_ = v___y_473_;
v___y_451_ = v___y_474_;
v___y_452_ = v___y_475_;
v___y_453_ = v___y_476_;
v___y_454_ = v___y_477_;
v___y_455_ = v___y_478_;
goto _start;
}
else
{
lean_dec_ref(v_arg_493_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
struct lean_results_1 _res = {v___y_494_, v___y_495_};
return _res;
}
}
case 10:
{
lean_object* v_expr_498_; 
v_expr_498_ = lean_ctor_get(v_e_448_, 1);
lean_inc_ref(v_expr_498_);
lean_dec_ref_known(v_e_448_, 2);
v_e_448_ = v_expr_498_;
v_a_449_ = v___y_472_;
v___y_450_ = v___y_473_;
v___y_451_ = v___y_474_;
v___y_452_ = v___y_475_;
v___y_453_ = v___y_476_;
v___y_454_ = v___y_477_;
v___y_455_ = v___y_478_;
goto _start;
}
case 11:
{
lean_object* v_struct_501_; 
v_struct_501_ = lean_ctor_get(v_e_448_, 2);
lean_inc_ref(v_struct_501_);
lean_dec_ref_known(v_e_448_, 3);
v_e_448_ = v_struct_501_;
v_a_449_ = v___y_472_;
v___y_450_ = v___y_473_;
v___y_451_ = v___y_474_;
v___y_452_ = v___y_475_;
v___y_453_ = v___y_476_;
v___y_454_ = v___y_477_;
v___y_455_ = v___y_478_;
goto _start;
}
default: 
{
lean_object* v___x_504_; uint8_t v_tag_505_; 
lean_dec_ref(v_e_448_);
lean_dec_ref(v_f_446_);
lean_dec_ref(v_p_445_);
v___x_504_ = lean_box(0);
v_tag_505_ = 0;
struct lean_results_1 _res = {v___x_504_, v_tag_505_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4___boxed(lean_object* v_p_521_, lean_object* v_f_522_, lean_object* v_stopWhenVisited_523_, lean_object* v_e_524_, lean_object* v_a_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_){
_start:
{
uint8_t v_stopWhenVisited_boxed_533_; lean_object* v_res_534_; 
v_stopWhenVisited_boxed_533_ = lean_unbox(v_stopWhenVisited_523_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4(v_p_521_, v_f_522_, v_stopWhenVisited_boxed_533_, v_e_524_, v_a_525_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_);
v_res_534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_534_, 0, _res.v0);
}
lean_dec(v___y_531_);
lean_dec_ref(v___y_530_);
lean_dec(v___y_529_);
lean_dec_ref(v___y_528_);
lean_dec(v___y_527_);
lean_dec_ref(v___y_526_);
lean_dec(v_a_525_);
return v_res_534_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2(lean_object* v_p_535_, lean_object* v_f_536_, lean_object* v_e_537_, uint8_t v_stopWhenVisited_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___y_548_; uint8_t v___y_549_; 
v___x_546_ = l_Lean_ForEachExprWhere_initCache;
v___x_547_ = lean_st_mk_ref(v___x_546_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4(v_p_535_, v_f_536_, v_stopWhenVisited_538_, v_e_537_, v___x_547_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_);
v___y_548_ = _res.v0;
v___y_549_ = _res.v1;
}
if (v___y_549_ == 0)
{
lean_object* v___x_550_; uint8_t v_tag_551_; 
v___x_550_ = lean_st_ref_get(v___x_547_);
lean_dec(v___x_547_);
lean_dec(v___x_550_);
v_tag_551_ = 0;
struct lean_results_1 _res = {v___y_548_, v_tag_551_};
return _res;
}
else
{
lean_dec(v___x_547_);
struct lean_results_1 _res = {v___y_548_, v___y_549_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2___boxed(lean_object* v_p_552_, lean_object* v_f_553_, lean_object* v_e_554_, lean_object* v_stopWhenVisited_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_){
_start:
{
uint8_t v_stopWhenVisited_boxed_563_; lean_object* v_res_564_; 
v_stopWhenVisited_boxed_563_ = lean_unbox(v_stopWhenVisited_555_);
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2(v_p_552_, v_f_553_, v_e_554_, v_stopWhenVisited_boxed_563_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_);
v_res_564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_564_, 0, _res.v0);
}
lean_dec(v___y_561_);
lean_dec_ref(v___y_560_);
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
return v_res_564_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4___redArg(lean_object* v_m_565_, lean_object* v_a_566_){
_start:
{
lean_object* v_buckets_567_; lean_object* v___x_568_; uint64_t v___x_569_; uint64_t v___x_570_; uint64_t v___x_571_; uint64_t v_fold_572_; uint64_t v___x_573_; uint64_t v___x_574_; uint64_t v___x_575_; size_t v___x_576_; size_t v___x_577_; size_t v___x_578_; size_t v___x_579_; size_t v___x_580_; lean_object* v___x_581_; uint8_t v___x_582_; 
v_buckets_567_ = lean_ctor_get(v_m_565_, 1);
v___x_568_ = lean_array_get_size(v_buckets_567_);
v___x_569_ = l_Lean_instHashableFVarId_hash(v_a_566_);
v___x_570_ = 32ULL;
v___x_571_ = lean_uint64_shift_right(v___x_569_, v___x_570_);
v_fold_572_ = lean_uint64_xor(v___x_569_, v___x_571_);
v___x_573_ = 16ULL;
v___x_574_ = lean_uint64_shift_right(v_fold_572_, v___x_573_);
v___x_575_ = lean_uint64_xor(v_fold_572_, v___x_574_);
v___x_576_ = lean_uint64_to_usize(v___x_575_);
v___x_577_ = lean_usize_of_nat(v___x_568_);
v___x_578_ = ((size_t)1ULL);
v___x_579_ = lean_usize_sub(v___x_577_, v___x_578_);
v___x_580_ = lean_usize_land(v___x_576_, v___x_579_);
v___x_581_ = lean_array_uget_borrowed(v_buckets_567_, v___x_580_);
v___x_582_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_Closure_markVisited_spec__0_spec__0___redArg(v_a_566_, v___x_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4___redArg___boxed(lean_object* v_m_583_, lean_object* v_a_584_){
_start:
{
uint8_t v_res_585_; lean_object* v_r_586_; 
v_res_585_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4___redArg(v_m_583_, v_a_584_);
lean_dec(v_a_584_);
lean_dec_ref(v_m_583_);
v_r_586_ = lean_box(v_res_585_);
return v_r_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectType___lam__0___boxed(lean_object* v_e_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_){
_start:
{
lean_object* v_res_595_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectType___lam__0(v_e_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_);
v_res_595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_595_, 0, _res.v0);
}
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
lean_dec(v___y_591_);
lean_dec_ref(v___y_590_);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec_ref(v_e_587_);
return v_res_595_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectType(lean_object* v_type_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_){
_start:
{
uint8_t v___x_605_; 
v___x_605_ = l_Lean_Expr_hasFVar(v_type_597_);
if (v___x_605_ == 0)
{
lean_object* v___x_606_; uint8_t v_tag_607_; 
lean_dec_ref(v_type_597_);
v___x_606_ = lean_box(0);
v_tag_607_ = 0;
struct lean_results_1 _res = {v___x_606_, v_tag_607_};
return _res;
}
else
{
lean_object* v___f_608_; lean_object* v___x_609_; uint8_t v___x_610_; 
v___f_608_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Closure_collectType___lam__0___boxed), 8, 0);
v___x_609_ = ((lean_object*)(l_Lean_Compiler_LCNF_Closure_collectType___closed__0));
v___x_610_ = 0;
return l_Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2(v___x_609_, v___f_608_, v_type_597_, v___x_610_, v_a_598_, v_a_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectParams_spec__0(lean_object* v_as_613_, size_t v_i_614_, size_t v_stop_615_, lean_object* v_b_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
uint8_t v___x_624_; 
v___x_624_ = lean_usize_dec_eq(v_i_614_, v_stop_615_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; lean_object* v_type_626_; lean_object* v___y_627_; uint8_t v___y_628_; 
v___x_625_ = lean_array_uget_borrowed(v_as_613_, v_i_614_);
v_type_626_ = lean_ctor_get(v___x_625_, 2);
lean_inc_ref(v_type_626_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectType(v_type_626_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
if (v___y_628_ == 0)
{
size_t v___x_629_; size_t v___x_630_; 
v___x_629_ = ((size_t)1ULL);
v___x_630_ = lean_usize_add(v_i_614_, v___x_629_);
v_i_614_ = v___x_630_;
v_b_616_ = v___y_627_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_627_, v___y_628_};
return _res;
}
}
else
{
uint8_t v_tag_633_; 
v_tag_633_ = 0;
struct lean_results_1 _res = {v_b_616_, v_tag_633_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectParams(lean_object* v_params_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_642_ = lean_unsigned_to_nat(0u);
v___x_643_ = lean_array_get_size(v_params_634_);
v___x_644_ = lean_box(0);
v___x_645_ = lean_nat_dec_lt(v___x_642_, v___x_643_);
if (v___x_645_ == 0)
{
uint8_t v_tag_646_; 
v_tag_646_ = 0;
struct lean_results_1 _res = {v___x_644_, v_tag_646_};
return _res;
}
else
{
size_t v___x_647_; size_t v___x_648_; 
v___x_647_ = ((size_t)0ULL);
v___x_648_ = lean_usize_of_nat(v___x_643_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectParams_spec__0(v_params_634_, v___x_647_, v___x_648_, v___x_644_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectArg(lean_object* v_arg_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_){
_start:
{
switch(lean_obj_tag(v_arg_651_))
{
case 0:
{
lean_object* v___x_659_; uint8_t v_tag_660_; 
v___x_659_ = lean_box(0);
v_tag_660_ = 0;
struct lean_results_1 _res = {v___x_659_, v_tag_660_};
return _res;
}
case 1:
{
lean_object* v_fvarId_661_; 
v_fvarId_661_ = lean_ctor_get(v_arg_651_, 0);
lean_inc(v_fvarId_661_);
lean_dec_ref_known(v_arg_651_, 1);
return l_Lean_Compiler_LCNF_Closure_collectFVar(v_fvarId_661_, v_a_652_, v_a_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_);
}
case 2:
{
lean_object* v_expr_664_; 
v_expr_664_ = lean_ctor_get(v_arg_651_, 0);
lean_inc_ref(v_expr_664_);
lean_dec_ref_known(v_arg_651_, 1);
return l_Lean_Compiler_LCNF_Closure_collectType(v_expr_664_, v_a_652_, v_a_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectLetValue_spec__7(lean_object* v_as_667_, size_t v_i_668_, size_t v_stop_669_, lean_object* v_b_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
uint8_t v___x_678_; 
v___x_678_ = lean_usize_dec_eq(v_i_668_, v_stop_669_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; lean_object* v___y_680_; uint8_t v___y_681_; 
v___x_679_ = lean_array_uget_borrowed(v_as_667_, v_i_668_);
lean_inc(v___x_679_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectArg(v___x_679_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
if (v___y_681_ == 0)
{
size_t v___x_682_; size_t v___x_683_; 
v___x_682_ = ((size_t)1ULL);
v___x_683_ = lean_usize_add(v_i_668_, v___x_682_);
v_i_668_ = v___x_683_;
v_b_670_ = v___y_680_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_680_, v___y_681_};
return _res;
}
}
else
{
uint8_t v_tag_686_; 
v_tag_686_ = 0;
struct lean_results_1 _res = {v_b_670_, v_tag_686_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectLetValue(lean_object* v_e_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_){
_start:
{
switch(lean_obj_tag(v_e_687_))
{
case 2:
{
lean_object* v_struct_695_; 
v_struct_695_ = lean_ctor_get(v_e_687_, 2);
lean_inc(v_struct_695_);
lean_dec_ref_known(v_e_687_, 3);
return l_Lean_Compiler_LCNF_Closure_collectFVar(v_struct_695_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
}
case 3:
{
lean_object* v_args_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; uint8_t v___x_702_; 
v_args_698_ = lean_ctor_get(v_e_687_, 2);
lean_inc_ref(v_args_698_);
lean_dec_ref_known(v_e_687_, 3);
v___x_699_ = lean_unsigned_to_nat(0u);
v___x_700_ = lean_array_get_size(v_args_698_);
v___x_701_ = lean_box(0);
v___x_702_ = lean_nat_dec_lt(v___x_699_, v___x_700_);
if (v___x_702_ == 0)
{
uint8_t v_tag_703_; 
lean_dec_ref(v_args_698_);
v_tag_703_ = 0;
struct lean_results_1 _res = {v___x_701_, v_tag_703_};
return _res;
}
else
{
size_t v___x_704_; size_t v___x_705_; lean_object* v___y_706_; uint8_t v___y_707_; 
v___x_704_ = ((size_t)0ULL);
v___x_705_ = lean_usize_of_nat(v___x_700_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectLetValue_spec__7(v_args_698_, v___x_704_, v___x_705_, v___x_701_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v___y_706_ = _res.v0;
v___y_707_ = _res.v1;
}
lean_dec_ref(v_args_698_);
struct lean_results_1 _res = {v___y_706_, v___y_707_};
return _res;
}
}
case 4:
{
lean_object* v_fvarId_708_; lean_object* v_args_709_; lean_object* v___y_710_; uint8_t v___y_711_; 
v_fvarId_708_ = lean_ctor_get(v_e_687_, 0);
lean_inc(v_fvarId_708_);
v_args_709_ = lean_ctor_get(v_e_687_, 1);
lean_inc_ref(v_args_709_);
lean_dec_ref_known(v_e_687_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectFVar(v_fvarId_708_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; uint8_t v___x_715_; 
lean_dec(v___y_710_);
v___x_712_ = lean_unsigned_to_nat(0u);
v___x_713_ = lean_array_get_size(v_args_709_);
v___x_714_ = lean_box(0);
v___x_715_ = lean_nat_dec_lt(v___x_712_, v___x_713_);
if (v___x_715_ == 0)
{
uint8_t v_tag_716_; 
lean_dec_ref(v_args_709_);
v_tag_716_ = 0;
struct lean_results_1 _res = {v___x_714_, v_tag_716_};
return _res;
}
else
{
size_t v___x_717_; size_t v___x_718_; lean_object* v___y_719_; uint8_t v___y_720_; 
v___x_717_ = ((size_t)0ULL);
v___x_718_ = lean_usize_of_nat(v___x_713_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectLetValue_spec__7(v_args_709_, v___x_717_, v___x_718_, v___x_714_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
lean_dec_ref(v_args_709_);
struct lean_results_1 _res = {v___y_719_, v___y_720_};
return _res;
}
}
else
{
lean_dec_ref(v_args_709_);
struct lean_results_1 _res = {v___y_710_, v___y_711_};
return _res;
}
}
default: 
{
lean_object* v___x_721_; uint8_t v_tag_722_; 
lean_dec(v_e_687_);
v___x_721_ = lean_box(0);
v_tag_722_ = 0;
struct lean_results_1 _res = {v___x_721_, v_tag_722_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectCode_spec__11(lean_object* v_as_723_, size_t v_i_724_, size_t v_stop_725_, lean_object* v_b_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_){
_start:
{
lean_object* v___y_735_; uint8_t v___x_741_; 
v___x_741_ = lean_usize_dec_eq(v_i_724_, v_stop_725_);
if (v___x_741_ == 0)
{
lean_object* v___x_742_; 
v___x_742_ = lean_array_uget_borrowed(v_as_723_, v_i_724_);
if (lean_obj_tag(v___x_742_) == 0)
{
lean_object* v_params_743_; lean_object* v_code_744_; lean_object* v___y_745_; uint8_t v___y_746_; 
v_params_743_ = lean_ctor_get(v___x_742_, 1);
v_code_744_ = lean_ctor_get(v___x_742_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectParams(v_params_743_, v___y_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
lean_object* v___x_747_; 
lean_dec(v___y_745_);
lean_inc_ref(v_code_744_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectCode(v_code_744_, v___y_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_);
v___x_747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_747_, 0, _res.v0);
}
v___y_735_ = v___x_747_;
goto v___jp_734_;
}
else
{
struct lean_results_1 _res = {v___y_745_, v___y_746_};
return _res;
}
}
else
{
lean_object* v_code_748_; lean_object* v___x_749_; 
v_code_748_ = lean_ctor_get(v___x_742_, 0);
lean_inc_ref(v_code_748_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectCode(v_code_748_, v___y_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_);
v___x_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_749_, 0, _res.v0);
}
v___y_735_ = v___x_749_;
goto v___jp_734_;
}
}
else
{
uint8_t v_tag_750_; 
v_tag_750_ = 0;
struct lean_results_1 _res = {v_b_726_, v_tag_750_};
return _res;
}
v___jp_734_:
{
if (lean_ptr_tag(v___y_735_) == 0)
{
lean_object* v_a_736_; size_t v___x_737_; size_t v___x_738_; 
v_a_736_ = lean_ctor_get(v___y_735_, 0);
lean_inc(v_a_736_);
lean_dec_ref_known(v___y_735_, 1);
v___x_737_ = ((size_t)1ULL);
v___x_738_ = lean_usize_add(v_i_724_, v___x_737_);
v_i_724_ = v___x_738_;
v_b_726_ = v_a_736_;
goto _start;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_735_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_735_);
lean_dec_ref(v___y_735_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectCode(lean_object* v_c_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
lean_object* v_decl_760_; lean_object* v_k_761_; lean_object* v___y_762_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; 
switch(lean_ptr_tag(v_c_751_))
{
case 0:
{
lean_object* v_decl_772_; lean_object* v_k_773_; lean_object* v_type_774_; lean_object* v_value_775_; lean_object* v___y_776_; uint8_t v___y_777_; 
v_decl_772_ = lean_ctor_get(v_c_751_, 0);
lean_inc_ref(v_decl_772_);
v_k_773_ = lean_ctor_get(v_c_751_, 1);
lean_inc_ref(v_k_773_);
lean_dec_ref_known(v_c_751_, 2);
v_type_774_ = lean_ctor_get(v_decl_772_, 2);
lean_inc_ref(v_type_774_);
v_value_775_ = lean_ctor_get(v_decl_772_, 3);
lean_inc(v_value_775_);
lean_dec_ref(v_decl_772_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectType(v_type_774_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
v___y_776_ = _res.v0;
v___y_777_ = _res.v1;
}
if (v___y_777_ == 0)
{
lean_object* v___y_778_; uint8_t v___y_779_; 
lean_dec(v___y_776_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectLetValue(v_value_775_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
if (v___y_779_ == 0)
{
lean_dec(v___y_778_);
v_c_751_ = v_k_773_;
goto _start;
}
else
{
lean_dec_ref(v_k_773_);
struct lean_results_1 _res = {v___y_778_, v___y_779_};
return _res;
}
}
else
{
lean_dec(v_value_775_);
lean_dec_ref(v_k_773_);
struct lean_results_1 _res = {v___y_776_, v___y_777_};
return _res;
}
}
case 3:
{
lean_object* v_args_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; uint8_t v___x_786_; 
v_args_782_ = lean_ctor_get(v_c_751_, 1);
lean_inc_ref(v_args_782_);
lean_dec_ref_known(v_c_751_, 2);
v___x_783_ = lean_unsigned_to_nat(0u);
v___x_784_ = lean_array_get_size(v_args_782_);
v___x_785_ = lean_box(0);
v___x_786_ = lean_nat_dec_lt(v___x_783_, v___x_784_);
if (v___x_786_ == 0)
{
uint8_t v_tag_787_; 
lean_dec_ref(v_args_782_);
v_tag_787_ = 0;
struct lean_results_1 _res = {v___x_785_, v_tag_787_};
return _res;
}
else
{
size_t v___x_788_; size_t v___x_789_; lean_object* v___y_790_; uint8_t v___y_791_; 
v___x_788_ = ((size_t)0ULL);
v___x_789_ = lean_usize_of_nat(v___x_784_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectLetValue_spec__7(v_args_782_, v___x_788_, v___x_789_, v___x_785_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
v___y_790_ = _res.v0;
v___y_791_ = _res.v1;
}
lean_dec_ref(v_args_782_);
struct lean_results_1 _res = {v___y_790_, v___y_791_};
return _res;
}
}
case 4:
{
lean_object* v_cases_792_; lean_object* v_resultType_793_; lean_object* v_discr_794_; lean_object* v_alts_795_; lean_object* v___y_796_; uint8_t v___y_797_; 
v_cases_792_ = lean_ctor_get(v_c_751_, 0);
lean_inc_ref(v_cases_792_);
lean_dec_ref_known(v_c_751_, 1);
v_resultType_793_ = lean_ctor_get(v_cases_792_, 1);
lean_inc_ref(v_resultType_793_);
v_discr_794_ = lean_ctor_get(v_cases_792_, 2);
lean_inc(v_discr_794_);
v_alts_795_ = lean_ctor_get(v_cases_792_, 3);
lean_inc_ref(v_alts_795_);
lean_dec_ref(v_cases_792_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectType(v_resultType_793_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
v___y_796_ = _res.v0;
v___y_797_ = _res.v1;
}
if (v___y_797_ == 0)
{
lean_object* v___y_798_; uint8_t v___y_799_; 
lean_dec(v___y_796_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectFVar(v_discr_794_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
v___y_798_ = _res.v0;
v___y_799_ = _res.v1;
}
if (v___y_799_ == 0)
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v___x_803_; 
lean_dec(v___y_798_);
v___x_800_ = lean_unsigned_to_nat(0u);
v___x_801_ = lean_array_get_size(v_alts_795_);
v___x_802_ = lean_box(0);
v___x_803_ = lean_nat_dec_lt(v___x_800_, v___x_801_);
if (v___x_803_ == 0)
{
uint8_t v_tag_804_; 
lean_dec_ref(v_alts_795_);
v_tag_804_ = 0;
struct lean_results_1 _res = {v___x_802_, v_tag_804_};
return _res;
}
else
{
size_t v___x_805_; size_t v___x_806_; lean_object* v___y_807_; uint8_t v___y_808_; 
v___x_805_ = ((size_t)0ULL);
v___x_806_ = lean_usize_of_nat(v___x_801_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectCode_spec__11(v_alts_795_, v___x_805_, v___x_806_, v___x_802_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
v___y_807_ = _res.v0;
v___y_808_ = _res.v1;
}
lean_dec_ref(v_alts_795_);
struct lean_results_1 _res = {v___y_807_, v___y_808_};
return _res;
}
}
else
{
lean_dec_ref(v_alts_795_);
struct lean_results_1 _res = {v___y_798_, v___y_799_};
return _res;
}
}
else
{
lean_dec_ref(v_alts_795_);
lean_dec(v_discr_794_);
struct lean_results_1 _res = {v___y_796_, v___y_797_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_809_; 
v_fvarId_809_ = lean_ctor_get(v_c_751_, 0);
lean_inc(v_fvarId_809_);
lean_dec_ref_known(v_c_751_, 1);
return l_Lean_Compiler_LCNF_Closure_collectFVar(v_fvarId_809_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
}
case 6:
{
lean_object* v_type_812_; 
v_type_812_ = lean_ctor_get(v_c_751_, 0);
lean_inc_ref(v_type_812_);
lean_dec_ref_known(v_c_751_, 1);
return l_Lean_Compiler_LCNF_Closure_collectType(v_type_812_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
}
default: 
{
lean_object* v_decl_815_; lean_object* v_k_816_; 
v_decl_815_ = lean_ctor_get(v_c_751_, 0);
lean_inc_ref(v_decl_815_);
v_k_816_ = lean_ctor_get(v_c_751_, 1);
lean_inc_ref(v_k_816_);
lean_dec_ref(v_c_751_);
v_decl_760_ = v_decl_815_;
v_k_761_ = v_k_816_;
v___y_762_ = v_a_752_;
v___y_763_ = v_a_753_;
v___y_764_ = v_a_754_;
v___y_765_ = v_a_755_;
v___y_766_ = v_a_756_;
v___y_767_ = v_a_757_;
goto v___jp_759_;
}
}
v___jp_759_:
{
lean_object* v___y_768_; uint8_t v___y_769_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectFunDecl(v_decl_760_, v___y_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v___y_768_ = _res.v0;
v___y_769_ = _res.v1;
}
if (v___y_769_ == 0)
{
lean_dec(v___y_768_);
v_c_751_ = v_k_761_;
v_a_752_ = v___y_762_;
v_a_753_ = v___y_763_;
v_a_754_ = v___y_764_;
v_a_755_ = v___y_765_;
v_a_756_ = v___y_766_;
v_a_757_ = v___y_767_;
goto _start;
}
else
{
lean_dec_ref(v_k_761_);
struct lean_results_1 _res = {v___y_768_, v___y_769_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectFunDecl(lean_object* v_decl_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_){
_start:
{
lean_object* v_params_825_; lean_object* v_type_826_; lean_object* v_value_827_; lean_object* v___y_828_; uint8_t v___y_829_; 
v_params_825_ = lean_ctor_get(v_decl_817_, 2);
lean_inc_ref(v_params_825_);
v_type_826_ = lean_ctor_get(v_decl_817_, 3);
lean_inc_ref(v_type_826_);
v_value_827_ = lean_ctor_get(v_decl_817_, 4);
lean_inc_ref(v_value_827_);
lean_dec_ref(v_decl_817_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectType(v_type_826_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_828_ = _res.v0;
v___y_829_ = _res.v1;
}
if (v___y_829_ == 0)
{
lean_object* v___y_830_; uint8_t v___y_831_; 
lean_dec(v___y_828_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectParams(v_params_825_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_830_ = _res.v0;
v___y_831_ = _res.v1;
}
lean_dec_ref(v_params_825_);
if (v___y_831_ == 0)
{
lean_dec(v___y_830_);
return l_Lean_Compiler_LCNF_Closure_collectCode(v_value_827_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
}
else
{
lean_dec_ref(v_value_827_);
struct lean_results_1 _res = {v___y_830_, v___y_831_};
return _res;
}
}
else
{
lean_dec_ref(v_value_827_);
lean_dec_ref(v_params_825_);
struct lean_results_1 _res = {v___y_828_, v___y_829_};
return _res;
}
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Closure_collectFVar___closed__3(void){
_start:
{
lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_837_ = ((lean_object*)(l_Lean_Compiler_LCNF_Closure_collectFVar___closed__2));
v___x_838_ = lean_unsigned_to_nat(10u);
v___x_839_ = lean_unsigned_to_nat(149u);
v___x_840_ = ((lean_object*)(l_Lean_Compiler_LCNF_Closure_collectFVar___closed__1));
v___x_841_ = ((lean_object*)(l_Lean_Compiler_LCNF_Closure_collectFVar___closed__0));
v___x_842_ = l_mkPanicMessageWithDecl(v___x_841_, v___x_840_, v___x_839_, v___x_838_, v___x_837_);
return v___x_842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectFVar(lean_object* v_fvarId_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_){
_start:
{
lean_object* v___x_851_; lean_object* v_visited_852_; uint8_t v___x_853_; 
v___x_851_ = lean_st_ref_get(v_a_845_);
v_visited_852_ = lean_ctor_get(v___x_851_, 0);
lean_inc_ref(v_visited_852_);
lean_dec(v___x_851_);
v___x_853_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4___redArg(v_visited_852_, v_fvarId_843_);
lean_dec_ref(v_visited_852_);
if (v___x_853_ == 0)
{
lean_object* v___y_854_; uint8_t v___y_855_; 
lean_inc(v_fvarId_843_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_markVisited___redArg(v_fvarId_843_, v_a_845_);
v___y_854_ = _res.v0;
v___y_855_ = _res.v1;
}
if (v___y_855_ == 0)
{
lean_object* v_inScope_856_; lean_object* v_abstract_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
lean_dec(v___y_854_);
v_inScope_856_ = lean_ctor_get(v_a_844_, 0);
v_abstract_857_ = lean_ctor_get(v_a_844_, 1);
lean_inc_ref(v_inScope_856_);
lean_inc(v_fvarId_843_);
v___x_858_ = lean_apply_1(v_inScope_856_, v_fvarId_843_);
v___x_859_ = lean_unbox(v___x_858_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; uint8_t v_tag_861_; 
lean_dec(v_fvarId_843_);
v___x_860_ = lean_box(0);
v_tag_861_ = 0;
struct lean_results_1 _res = {v___x_860_, v_tag_861_};
return _res;
}
else
{
uint8_t v___x_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v___x_862_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findFunDecl_x3f___redArg(v___x_862_, v_fvarId_843_, v_a_847_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
if (lean_obj_tag(v___y_863_) == 1)
{
lean_object* v_val_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_910_; 
lean_dec(v_fvarId_843_);
v_val_865_ = lean_ctor_get(v___y_863_, 0);
v_isSharedCheck_910_ = !lean_is_exclusive(v___y_863_);
if (v_isSharedCheck_910_ == 0)
{
v___x_867_ = v___y_863_;
v_isShared_868_ = v_isSharedCheck_910_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_val_865_);
lean_dec(v___y_863_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_910_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v_fvarId_869_; lean_object* v_binderName_870_; lean_object* v_type_871_; lean_object* v___x_872_; uint8_t v___x_873_; 
v_fvarId_869_ = lean_ctor_get(v_val_865_, 0);
v_binderName_870_ = lean_ctor_get(v_val_865_, 1);
v_type_871_ = lean_ctor_get(v_val_865_, 3);
lean_inc_ref(v_abstract_857_);
lean_inc(v_fvarId_869_);
v___x_872_ = lean_apply_1(v_abstract_857_, v_fvarId_869_);
v___x_873_ = lean_unbox(v___x_872_);
if (v___x_873_ == 0)
{
lean_object* v___y_874_; uint8_t v___y_875_; 
lean_inc(v_val_865_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectFunDecl(v_val_865_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_);
v___y_874_ = _res.v0;
v___y_875_ = _res.v1;
}
if (v___y_875_ == 0)
{
lean_object* v___x_876_; lean_object* v_visited_877_; lean_object* v_params_878_; lean_object* v_decls_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_893_; 
lean_dec(v___y_874_);
v___x_876_ = lean_st_ref_take(v_a_845_);
v_visited_877_ = lean_ctor_get(v___x_876_, 0);
v_params_878_ = lean_ctor_get(v___x_876_, 1);
v_decls_879_ = lean_ctor_get(v___x_876_, 2);
v_isSharedCheck_893_ = !lean_is_exclusive(v___x_876_);
if (v_isSharedCheck_893_ == 0)
{
v___x_881_ = v___x_876_;
v_isShared_882_ = v_isSharedCheck_893_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_decls_879_);
lean_inc(v_params_878_);
lean_inc(v_visited_877_);
lean_dec(v___x_876_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_893_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v___x_883_; lean_object* v___x_885_; 
v___x_883_ = lean_box(0);
if (v_isShared_868_ == 0)
{
v___x_885_ = v___x_867_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_val_865_);
v___x_885_ = v_reuseFailAlloc_892_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_886_; lean_object* v___x_888_; 
v___x_886_ = lean_array_push(v_decls_879_, v___x_885_);
if (v_isShared_882_ == 0)
{
lean_ctor_set(v___x_881_, 2, v___x_886_);
v___x_888_ = v___x_881_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v_visited_877_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v_params_878_);
lean_ctor_set(v_reuseFailAlloc_891_, 2, v___x_886_);
v___x_888_ = v_reuseFailAlloc_891_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
lean_object* v___x_889_; uint8_t v_tag_890_; 
v___x_889_ = lean_st_ref_put(v_a_845_, v___x_888_);
v_tag_890_ = 0;
struct lean_results_1 _res = {v___x_883_, v_tag_890_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_867_);
lean_dec(v_val_865_);
struct lean_results_1 _res = {v___y_874_, v___y_875_};
return _res;
}
}
else
{
lean_object* v___x_894_; lean_object* v_visited_895_; lean_object* v_params_896_; lean_object* v_decls_897_; lean_object* v___x_899_; uint8_t v_isShared_900_; uint8_t v_isSharedCheck_909_; 
lean_inc_ref(v_type_871_);
lean_inc(v_binderName_870_);
lean_inc(v_fvarId_869_);
lean_del_object(v___x_867_);
lean_dec(v_val_865_);
v___x_894_ = lean_st_ref_take(v_a_845_);
v_visited_895_ = lean_ctor_get(v___x_894_, 0);
v_params_896_ = lean_ctor_get(v___x_894_, 1);
v_decls_897_ = lean_ctor_get(v___x_894_, 2);
v_isSharedCheck_909_ = !lean_is_exclusive(v___x_894_);
if (v_isSharedCheck_909_ == 0)
{
v___x_899_ = v___x_894_;
v_isShared_900_ = v_isSharedCheck_909_;
goto v_resetjp_898_;
}
else
{
lean_inc(v_decls_897_);
lean_inc(v_params_896_);
lean_inc(v_visited_895_);
lean_dec(v___x_894_);
v___x_899_ = lean_box(0);
v_isShared_900_ = v_isSharedCheck_909_;
goto v_resetjp_898_;
}
v_resetjp_898_:
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_905_; 
v___x_901_ = lean_box(0);
v___x_902_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_902_, 0, v_fvarId_869_);
lean_ctor_set(v___x_902_, 1, v_binderName_870_);
lean_ctor_set(v___x_902_, 2, v_type_871_);
lean_ctor_set_uint8(v___x_902_, sizeof(void*)*3, v___x_853_);
v___x_903_ = lean_array_push(v_params_896_, v___x_902_);
if (v_isShared_900_ == 0)
{
lean_ctor_set(v___x_899_, 1, v___x_903_);
v___x_905_ = v___x_899_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_visited_895_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v___x_903_);
lean_ctor_set(v_reuseFailAlloc_908_, 2, v_decls_897_);
v___x_905_ = v_reuseFailAlloc_908_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
lean_object* v___x_906_; uint8_t v_tag_907_; 
v___x_906_ = lean_st_ref_put(v_a_845_, v___x_905_);
v_tag_907_ = 0;
struct lean_results_1 _res = {v___x_901_, v_tag_907_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_911_; uint8_t v___y_912_; 
lean_dec(v___y_863_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findParam_x3f___redArg(v___x_862_, v_fvarId_843_, v_a_847_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
if (v___y_912_ == 0)
{
if (lean_obj_tag(v___y_911_) == 1)
{
lean_object* v_val_913_; lean_object* v_type_914_; lean_object* v___y_915_; uint8_t v___y_916_; 
lean_dec(v_fvarId_843_);
v_val_913_ = lean_ctor_get(v___y_911_, 0);
lean_inc(v_val_913_);
lean_dec_ref_known(v___y_911_, 1);
v_type_914_ = lean_ctor_get(v_val_913_, 2);
lean_inc_ref(v_type_914_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectType(v_type_914_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_);
v___y_915_ = _res.v0;
v___y_916_ = _res.v1;
}
if (v___y_916_ == 0)
{
lean_object* v___x_917_; lean_object* v_visited_918_; lean_object* v_params_919_; lean_object* v_decls_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_931_; 
lean_dec(v___y_915_);
v___x_917_ = lean_st_ref_take(v_a_845_);
v_visited_918_ = lean_ctor_get(v___x_917_, 0);
v_params_919_ = lean_ctor_get(v___x_917_, 1);
v_decls_920_ = lean_ctor_get(v___x_917_, 2);
v_isSharedCheck_931_ = !lean_is_exclusive(v___x_917_);
if (v_isSharedCheck_931_ == 0)
{
v___x_922_ = v___x_917_;
v_isShared_923_ = v_isSharedCheck_931_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_decls_920_);
lean_inc(v_params_919_);
lean_inc(v_visited_918_);
lean_dec(v___x_917_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_931_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_927_; 
v___x_924_ = lean_box(0);
v___x_925_ = lean_array_push(v_params_919_, v_val_913_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 1, v___x_925_);
v___x_927_ = v___x_922_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v_visited_918_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v___x_925_);
lean_ctor_set(v_reuseFailAlloc_930_, 2, v_decls_920_);
v___x_927_ = v_reuseFailAlloc_930_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
lean_object* v___x_928_; uint8_t v_tag_929_; 
v___x_928_ = lean_st_ref_put(v_a_845_, v___x_927_);
v_tag_929_ = 0;
struct lean_results_1 _res = {v___x_924_, v_tag_929_};
return _res;
}
}
}
else
{
lean_dec(v_val_913_);
struct lean_results_1 _res = {v___y_915_, v___y_916_};
return _res;
}
}
else
{
lean_object* v___y_932_; uint8_t v___y_933_; 
lean_dec(v___y_911_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v___x_862_, v_fvarId_843_, v_a_847_);
v___y_932_ = _res.v0;
v___y_933_ = _res.v1;
}
lean_dec(v_fvarId_843_);
if (v___y_933_ == 0)
{
if (lean_obj_tag(v___y_932_) == 1)
{
lean_object* v_val_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_982_; 
v_val_934_ = lean_ctor_get(v___y_932_, 0);
v_isSharedCheck_982_ = !lean_is_exclusive(v___y_932_);
if (v_isSharedCheck_982_ == 0)
{
v___x_936_ = v___y_932_;
v_isShared_937_ = v_isSharedCheck_982_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_val_934_);
lean_dec(v___y_932_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_982_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v_fvarId_938_; lean_object* v_binderName_939_; lean_object* v_type_940_; lean_object* v_value_941_; lean_object* v___y_942_; uint8_t v___y_943_; 
v_fvarId_938_ = lean_ctor_get(v_val_934_, 0);
v_binderName_939_ = lean_ctor_get(v_val_934_, 1);
v_type_940_ = lean_ctor_get(v_val_934_, 2);
v_value_941_ = lean_ctor_get(v_val_934_, 3);
lean_inc_ref(v_type_940_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectType(v_type_940_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_);
v___y_942_ = _res.v0;
v___y_943_ = _res.v1;
}
if (v___y_943_ == 0)
{
lean_object* v___x_944_; uint8_t v___x_945_; 
lean_dec(v___y_942_);
lean_inc_ref(v_abstract_857_);
lean_inc(v_fvarId_938_);
v___x_944_ = lean_apply_1(v_abstract_857_, v_fvarId_938_);
v___x_945_ = lean_unbox(v___x_944_);
if (v___x_945_ == 0)
{
lean_object* v___y_946_; uint8_t v___y_947_; 
lean_inc(v_value_941_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectLetValue(v_value_941_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_);
v___y_946_ = _res.v0;
v___y_947_ = _res.v1;
}
if (v___y_947_ == 0)
{
lean_object* v___x_948_; lean_object* v_visited_949_; lean_object* v_params_950_; lean_object* v_decls_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_965_; 
lean_dec(v___y_946_);
v___x_948_ = lean_st_ref_take(v_a_845_);
v_visited_949_ = lean_ctor_get(v___x_948_, 0);
v_params_950_ = lean_ctor_get(v___x_948_, 1);
v_decls_951_ = lean_ctor_get(v___x_948_, 2);
v_isSharedCheck_965_ = !lean_is_exclusive(v___x_948_);
if (v_isSharedCheck_965_ == 0)
{
v___x_953_ = v___x_948_;
v_isShared_954_ = v_isSharedCheck_965_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_decls_951_);
lean_inc(v_params_950_);
lean_inc(v_visited_949_);
lean_dec(v___x_948_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_965_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_955_; lean_object* v___x_957_; 
v___x_955_ = lean_box(0);
if (v_isShared_937_ == 0)
{
lean_ctor_set_tag(v___x_936_, 0);
v___x_957_ = v___x_936_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_val_934_);
v___x_957_ = v_reuseFailAlloc_964_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
lean_object* v___x_958_; lean_object* v___x_960_; 
v___x_958_ = lean_array_push(v_decls_951_, v___x_957_);
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 2, v___x_958_);
v___x_960_ = v___x_953_;
goto v_reusejp_959_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_visited_949_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v_params_950_);
lean_ctor_set(v_reuseFailAlloc_963_, 2, v___x_958_);
v___x_960_ = v_reuseFailAlloc_963_;
goto v_reusejp_959_;
}
v_reusejp_959_:
{
lean_object* v___x_961_; uint8_t v_tag_962_; 
v___x_961_ = lean_st_ref_put(v_a_845_, v___x_960_);
v_tag_962_ = 0;
struct lean_results_1 _res = {v___x_955_, v_tag_962_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_936_);
lean_dec(v_val_934_);
struct lean_results_1 _res = {v___y_946_, v___y_947_};
return _res;
}
}
else
{
lean_object* v___x_966_; lean_object* v_visited_967_; lean_object* v_params_968_; lean_object* v_decls_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_981_; 
lean_inc_ref(v_type_940_);
lean_inc(v_binderName_939_);
lean_inc(v_fvarId_938_);
lean_del_object(v___x_936_);
lean_dec(v_val_934_);
v___x_966_ = lean_st_ref_take(v_a_845_);
v_visited_967_ = lean_ctor_get(v___x_966_, 0);
v_params_968_ = lean_ctor_get(v___x_966_, 1);
v_decls_969_ = lean_ctor_get(v___x_966_, 2);
v_isSharedCheck_981_ = !lean_is_exclusive(v___x_966_);
if (v_isSharedCheck_981_ == 0)
{
v___x_971_ = v___x_966_;
v_isShared_972_ = v_isSharedCheck_981_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_decls_969_);
lean_inc(v_params_968_);
lean_inc(v_visited_967_);
lean_dec(v___x_966_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_981_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_977_; 
v___x_973_ = lean_box(0);
v___x_974_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_974_, 0, v_fvarId_938_);
lean_ctor_set(v___x_974_, 1, v_binderName_939_);
lean_ctor_set(v___x_974_, 2, v_type_940_);
lean_ctor_set_uint8(v___x_974_, sizeof(void*)*3, v___x_853_);
v___x_975_ = lean_array_push(v_params_968_, v___x_974_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 1, v___x_975_);
v___x_977_ = v___x_971_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v_visited_967_);
lean_ctor_set(v_reuseFailAlloc_980_, 1, v___x_975_);
lean_ctor_set(v_reuseFailAlloc_980_, 2, v_decls_969_);
v___x_977_ = v_reuseFailAlloc_980_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
lean_object* v___x_978_; uint8_t v_tag_979_; 
v___x_978_ = lean_st_ref_put(v_a_845_, v___x_977_);
v_tag_979_ = 0;
struct lean_results_1 _res = {v___x_973_, v_tag_979_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_936_);
lean_dec(v_val_934_);
struct lean_results_1 _res = {v___y_942_, v___y_943_};
return _res;
}
}
}
else
{
lean_object* v___x_983_; 
lean_dec(v___y_932_);
v___x_983_ = lean_obj_once(&l_Lean_Compiler_LCNF_Closure_collectFVar___closed__3, &l_Lean_Compiler_LCNF_Closure_collectFVar___closed__3_once, _init_l_Lean_Compiler_LCNF_Closure_collectFVar___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__5(v___x_983_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_);
}
}
else
{
uint8_t v_tag_986_; 
v_tag_986_ = 1;
struct lean_results_1 _res = {v___y_932_, v_tag_986_};
return _res;
}
}
}
else
{
uint8_t v_tag_987_; 
lean_dec(v_fvarId_843_);
v_tag_987_ = 1;
struct lean_results_1 _res = {v___y_911_, v_tag_987_};
return _res;
}
}
}
else
{
uint8_t v_tag_988_; 
lean_dec(v_fvarId_843_);
v_tag_988_ = 1;
struct lean_results_1 _res = {v___y_863_, v_tag_988_};
return _res;
}
}
}
else
{
lean_dec(v_fvarId_843_);
struct lean_results_1 _res = {v___y_854_, v___y_855_};
return _res;
}
}
else
{
lean_object* v___x_989_; uint8_t v_tag_990_; 
lean_dec(v_fvarId_843_);
v___x_989_ = lean_box(0);
v_tag_990_ = 0;
struct lean_results_1 _res = {v___x_989_, v_tag_990_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_collectType___lam__0(lean_object* v_e_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
lean_object* v___x_999_; 
v___x_999_ = l_Lean_Expr_fvarId_x21(v_e_991_);
return l_Lean_Compiler_LCNF_Closure_collectFVar(v___x_999_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectArg___boxed(lean_object* v_arg_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_){
_start:
{
lean_object* v_res_1010_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectArg(v_arg_1002_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_, v_a_1007_, v_a_1008_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v_a_1008_);
lean_dec_ref(v_a_1007_);
lean_dec(v_a_1006_);
lean_dec_ref(v_a_1005_);
lean_dec(v_a_1004_);
lean_dec_ref(v_a_1003_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectType___boxed(lean_object* v_type_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_){
_start:
{
lean_object* v_res_1019_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectType(v_type_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v_res_1019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1019_, 0, _res.v0);
}
lean_dec(v_a_1017_);
lean_dec_ref(v_a_1016_);
lean_dec(v_a_1015_);
lean_dec_ref(v_a_1014_);
lean_dec(v_a_1013_);
lean_dec_ref(v_a_1012_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectFunDecl___boxed(lean_object* v_decl_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_){
_start:
{
lean_object* v_res_1028_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectFunDecl(v_decl_1020_, v_a_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_);
v_res_1028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1028_, 0, _res.v0);
}
lean_dec(v_a_1026_);
lean_dec_ref(v_a_1025_);
lean_dec(v_a_1024_);
lean_dec_ref(v_a_1023_);
lean_dec(v_a_1022_);
lean_dec_ref(v_a_1021_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectParams___boxed(lean_object* v_params_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_){
_start:
{
lean_object* v_res_1037_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectParams(v_params_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_);
v_res_1037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1037_, 0, _res.v0);
}
lean_dec(v_a_1035_);
lean_dec_ref(v_a_1034_);
lean_dec(v_a_1033_);
lean_dec_ref(v_a_1032_);
lean_dec(v_a_1031_);
lean_dec_ref(v_a_1030_);
lean_dec_ref(v_params_1029_);
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectLetValue_spec__7___boxed(lean_object* v_as_1038_, lean_object* v_i_1039_, lean_object* v_stop_1040_, lean_object* v_b_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
size_t v_i_boxed_1049_; size_t v_stop_boxed_1050_; lean_object* v_res_1051_; 
v_i_boxed_1049_ = lean_unbox_usize(v_i_1039_);
lean_dec(v_i_1039_);
v_stop_boxed_1050_ = lean_unbox_usize(v_stop_1040_);
lean_dec(v_stop_1040_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectLetValue_spec__7(v_as_1038_, v_i_boxed_1049_, v_stop_boxed_1050_, v_b_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
v_res_1051_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1051_, 0, _res.v0);
}
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec_ref(v_as_1038_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectParams_spec__0___boxed(lean_object* v_as_1052_, lean_object* v_i_1053_, lean_object* v_stop_1054_, lean_object* v_b_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
size_t v_i_boxed_1063_; size_t v_stop_boxed_1064_; lean_object* v_res_1065_; 
v_i_boxed_1063_ = lean_unbox_usize(v_i_1053_);
lean_dec(v_i_1053_);
v_stop_boxed_1064_ = lean_unbox_usize(v_stop_1054_);
lean_dec(v_stop_1054_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectParams_spec__0(v_as_1052_, v_i_boxed_1063_, v_stop_boxed_1064_, v_b_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_);
v_res_1065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1065_, 0, _res.v0);
}
lean_dec(v___y_1061_);
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec_ref(v_as_1052_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectCode_spec__11___boxed(lean_object* v_as_1066_, lean_object* v_i_1067_, lean_object* v_stop_1068_, lean_object* v_b_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
size_t v_i_boxed_1077_; size_t v_stop_boxed_1078_; lean_object* v_res_1079_; 
v_i_boxed_1077_ = lean_unbox_usize(v_i_1067_);
lean_dec(v_i_1067_);
v_stop_boxed_1078_ = lean_unbox_usize(v_stop_1068_);
lean_dec(v_stop_1068_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_collectCode_spec__11(v_as_1066_, v_i_boxed_1077_, v_stop_boxed_1078_, v_b_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_);
v_res_1079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1079_, 0, _res.v0);
}
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
lean_dec_ref(v_as_1066_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectLetValue___boxed(lean_object* v_e_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_){
_start:
{
lean_object* v_res_1088_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectLetValue(v_e_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
lean_dec(v_a_1084_);
lean_dec_ref(v_a_1083_);
lean_dec(v_a_1082_);
lean_dec_ref(v_a_1081_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectCode___boxed(lean_object* v_c_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_){
_start:
{
lean_object* v_res_1097_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectCode(v_c_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_);
v_res_1097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1097_, 0, _res.v0);
}
lean_dec(v_a_1095_);
lean_dec_ref(v_a_1094_);
lean_dec(v_a_1093_);
lean_dec_ref(v_a_1092_);
lean_dec(v_a_1091_);
lean_dec_ref(v_a_1090_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_collectFVar___boxed(lean_object* v_fvarId_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v_res_1106_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_collectFVar(v_fvarId_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_);
v_res_1106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1106_, 0, _res.v0);
}
lean_dec(v_a_1104_);
lean_dec_ref(v_a_1103_);
lean_dec(v_a_1102_);
lean_dec_ref(v_a_1101_);
lean_dec(v_a_1100_);
lean_dec_ref(v_a_1099_);
return v_res_1106_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4(lean_object* v_00_u03b2_1107_, lean_object* v_m_1108_, lean_object* v_a_1109_){
_start:
{
uint8_t v___x_1110_; 
v___x_1110_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4___redArg(v_m_1108_, v_a_1109_);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4___boxed(lean_object* v_00_u03b2_1111_, lean_object* v_m_1112_, lean_object* v_a_1113_){
_start:
{
uint8_t v_res_1114_; lean_object* v_r_1115_; 
v_res_1114_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Closure_collectFVar_spec__4(v_00_u03b2_1111_, v_m_1112_, v_a_1113_);
lean_dec(v_a_1113_);
lean_dec_ref(v_m_1112_);
v_r_1115_ = lean_box(v_res_1114_);
return v_r_1115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9(lean_object* v_e_1116_, lean_object* v_a_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
return l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9___redArg(v_e_1116_, v_a_1117_);
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9___boxed(lean_object* v_e_1127_, lean_object* v_a_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v_res_1136_; 
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__9(v_e_1127_, v_a_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
v_res_1136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1136_, 0, _res.v0);
}
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec_ref(v___y_1129_);
lean_dec(v_a_1128_);
return v_res_1136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10(lean_object* v_e_1137_, lean_object* v_a_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
return l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10___redArg(v_e_1137_, v_a_1138_);
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10___boxed(lean_object* v_e_1148_, lean_object* v_a_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_){
_start:
{
lean_object* v_res_1157_; 
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10(v_e_1148_, v_a_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_);
v_res_1157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1157_, 0, _res.v0);
}
lean_dec(v___y_1155_);
lean_dec_ref(v___y_1154_);
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v_a_1149_);
return v_res_1157_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14(lean_object* v_00_u03b2_1158_, lean_object* v_m_1159_, lean_object* v_a_1160_){
_start:
{
uint8_t v___x_1161_; 
v___x_1161_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14___redArg(v_m_1159_, v_a_1160_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14___boxed(lean_object* v_00_u03b2_1162_, lean_object* v_m_1163_, lean_object* v_a_1164_){
_start:
{
uint8_t v_res_1165_; lean_object* v_r_1166_; 
v_res_1165_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14(v_00_u03b2_1162_, v_m_1163_, v_a_1164_);
lean_dec_ref(v_a_1164_);
lean_dec_ref(v_m_1163_);
v_r_1166_ = lean_box(v_res_1165_);
return v_r_1166_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15(lean_object* v_00_u03b2_1167_, lean_object* v_m_1168_, lean_object* v_a_1169_, lean_object* v_b_1170_){
_start:
{
lean_object* v___x_1171_; 
v___x_1171_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15___redArg(v_m_1168_, v_a_1169_, v_b_1170_);
return v___x_1171_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15(lean_object* v_00_u03b2_1172_, lean_object* v_a_1173_, lean_object* v_x_1174_){
_start:
{
uint8_t v___x_1175_; 
v___x_1175_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___redArg(v_a_1173_, v_x_1174_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15___boxed(lean_object* v_00_u03b2_1176_, lean_object* v_a_1177_, lean_object* v_x_1178_){
_start:
{
uint8_t v_res_1179_; lean_object* v_r_1180_; 
v_res_1179_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__14_spec__15(v_00_u03b2_1176_, v_a_1177_, v_x_1178_);
lean_dec(v_x_1178_);
lean_dec_ref(v_a_1177_);
v_r_1180_ = lean_box(v_res_1179_);
return v_r_1180_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17(lean_object* v_00_u03b2_1181_, lean_object* v_data_1182_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17___redArg(v_data_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18(lean_object* v_00_u03b2_1184_, lean_object* v_i_1185_, lean_object* v_source_1186_, lean_object* v_target_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18___redArg(v_i_1185_, v_source_1186_, v_target_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18_spec__19(lean_object* v_00_u03b2_1189_, lean_object* v_x_1190_, lean_object* v_x_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_Compiler_LCNF_Closure_collectType_spec__2_spec__4_spec__10_spec__15_spec__17_spec__18_spec__19___redArg(v_x_1190_, v_x_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1___redArg(lean_object* v_k_1193_, lean_object* v_t_1194_){
_start:
{
if (!lean_is_scalar(v_t_1194_))
{
lean_object* v_k_1195_; lean_object* v_l_1196_; lean_object* v_r_1197_; uint8_t v___x_1198_; 
v_k_1195_ = lean_ctor_get(v_t_1194_, 1);
v_l_1196_ = lean_ctor_get(v_t_1194_, 3);
v_r_1197_ = lean_ctor_get(v_t_1194_, 4);
v___x_1198_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1193_, v_k_1195_);
switch(v___x_1198_)
{
case 0:
{
v_t_1194_ = v_l_1196_;
goto _start;
}
case 1:
{
uint8_t v___x_1200_; 
v___x_1200_ = 1;
return v___x_1200_;
}
case 2:
{
v_t_1194_ = v_r_1197_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1202_; 
v___x_1202_ = 0;
return v___x_1202_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1___redArg___boxed(lean_object* v_k_1203_, lean_object* v_t_1204_){
_start:
{
uint8_t v_res_1205_; lean_object* v_r_1206_; 
v_res_1205_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1___redArg(v_k_1203_, v_t_1204_);
lean_dec(v_t_1204_);
lean_dec(v_k_1203_);
v_r_1206_ = lean_box(v_res_1205_);
return v_r_1206_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_run_spec__2(lean_object* v_a_1207_, lean_object* v_as_1208_, size_t v_i_1209_, size_t v_stop_1210_, lean_object* v_b_1211_){
_start:
{
lean_object* v___y_1213_; uint8_t v___x_1217_; 
v___x_1217_ = lean_usize_dec_eq(v_i_1209_, v_stop_1210_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
v___x_1218_ = lean_array_uget_borrowed(v_as_1208_, v_i_1209_);
v___x_1219_ = l_Lean_Compiler_LCNF_CodeDecl_fvarId(v___x_1218_);
v___x_1220_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1___redArg(v___x_1219_, v_a_1207_);
lean_dec(v___x_1219_);
if (v___x_1220_ == 0)
{
lean_object* v___x_1221_; 
lean_inc(v___x_1218_);
v___x_1221_ = lean_array_push(v_b_1211_, v___x_1218_);
v___y_1213_ = v___x_1221_;
goto v___jp_1212_;
}
else
{
v___y_1213_ = v_b_1211_;
goto v___jp_1212_;
}
}
else
{
return v_b_1211_;
}
v___jp_1212_:
{
size_t v___x_1214_; size_t v___x_1215_; 
v___x_1214_ = ((size_t)1ULL);
v___x_1215_ = lean_usize_add(v_i_1209_, v___x_1214_);
v_i_1209_ = v___x_1215_;
v_b_1211_ = v___y_1213_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_run_spec__2___boxed(lean_object* v_a_1222_, lean_object* v_as_1223_, lean_object* v_i_1224_, lean_object* v_stop_1225_, lean_object* v_b_1226_){
_start:
{
size_t v_i_boxed_1227_; size_t v_stop_boxed_1228_; lean_object* v_res_1229_; 
v_i_boxed_1227_ = lean_unbox_usize(v_i_1224_);
lean_dec(v_i_1224_);
v_stop_boxed_1228_ = lean_unbox_usize(v_stop_1225_);
lean_dec(v_stop_1225_);
v_res_1229_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_run_spec__2(v_a_1222_, v_as_1223_, v_i_boxed_1227_, v_stop_boxed_1228_, v_b_1226_);
lean_dec_ref(v_as_1223_);
lean_dec(v_a_1222_);
return v_res_1229_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0___redArg(lean_object* v_as_1230_, size_t v_sz_1231_, size_t v_i_1232_, lean_object* v_b_1233_){
_start:
{
uint8_t v___x_1235_; 
v___x_1235_ = lean_usize_dec_lt(v_i_1232_, v_sz_1231_);
if (v___x_1235_ == 0)
{
uint8_t v_tag_1236_; 
v_tag_1236_ = 0;
struct lean_results_1 _res = {v_b_1233_, v_tag_1236_};
return _res;
}
else
{
lean_object* v_a_1237_; lean_object* v_fvarId_1238_; lean_object* v___x_1239_; size_t v___x_1240_; size_t v___x_1241_; 
v_a_1237_ = lean_array_uget_borrowed(v_as_1230_, v_i_1232_);
v_fvarId_1238_ = lean_ctor_get(v_a_1237_, 0);
lean_inc(v_fvarId_1238_);
v___x_1239_ = l_Lean_FVarIdSet_insert(v_b_1233_, v_fvarId_1238_);
v___x_1240_ = ((size_t)1ULL);
v___x_1241_ = lean_usize_add(v_i_1232_, v___x_1240_);
v_i_1232_ = v___x_1241_;
v_b_1233_ = v___x_1239_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0___redArg___boxed(lean_object* v_as_1244_, lean_object* v_sz_1245_, lean_object* v_i_1246_, lean_object* v_b_1247_, lean_object* v___y_1248_){
_start:
{
size_t v_sz_boxed_1249_; size_t v_i_boxed_1250_; lean_object* v_res_1251_; 
v_sz_boxed_1249_ = lean_unbox_usize(v_sz_1245_);
lean_dec(v_sz_1245_);
v_i_boxed_1250_ = lean_unbox_usize(v_i_1246_);
lean_dec(v_i_1246_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0___redArg(v_as_1244_, v_sz_boxed_1249_, v_i_boxed_1250_, v_b_1247_);
v_res_1251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1251_, 0, _res.v0);
}
lean_dec_ref(v_as_1244_);
return v_res_1251_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Closure_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1254_ = ((lean_object*)(l_Lean_Compiler_LCNF_Closure_run___redArg___closed__0));
v___x_1255_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v___x_1256_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1255_);
lean_ctor_set(v___x_1256_, 1, v___x_1254_);
lean_ctor_set(v___x_1256_, 2, v___x_1254_);
return v___x_1256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_run___redArg(lean_object* v_x_1257_, lean_object* v_inScope_1258_, lean_object* v_abstract_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_){
_start:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1265_ = lean_box(1);
v___x_1266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1266_, 0, v_inScope_1258_);
lean_ctor_set(v___x_1266_, 1, v_abstract_1259_);
v___x_1267_ = lean_unsigned_to_nat(0u);
v___x_1268_ = ((lean_object*)(l_Lean_Compiler_LCNF_Closure_run___redArg___closed__0));
v___x_1269_ = lean_obj_once(&l_Lean_Compiler_LCNF_Closure_run___redArg___closed__1, &l_Lean_Compiler_LCNF_Closure_run___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Closure_run___redArg___closed__1);
v___x_1270_ = lean_st_mk_ref(v___x_1269_);
lean_inc(v_a_1263_);
lean_inc_ref(v_a_1262_);
lean_inc(v_a_1261_);
lean_inc_ref(v_a_1260_);
lean_inc(v___x_1270_);
v___x_1271_ = lean_apply_7(v_x_1257_, v___x_1266_, v___x_1270_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_, lean_box(0));
if (lean_ptr_tag(v___x_1271_) == 0)
{
lean_object* v_a_1272_; lean_object* v___x_1273_; lean_object* v_params_1274_; lean_object* v_decls_1275_; size_t v_sz_1276_; size_t v___x_1277_; lean_object* v___y_1278_; uint8_t v___y_1279_; 
v_a_1272_ = lean_ctor_get(v___x_1271_, 0);
lean_inc(v_a_1272_);
lean_dec_ref_known(v___x_1271_, 1);
v___x_1273_ = lean_st_ref_get(v___x_1270_);
lean_dec(v___x_1270_);
v_params_1274_ = lean_ctor_get(v___x_1273_, 1);
lean_inc_ref(v_params_1274_);
v_decls_1275_ = lean_ctor_get(v___x_1273_, 2);
lean_inc_ref(v_decls_1275_);
lean_dec(v___x_1273_);
v_sz_1276_ = lean_array_size(v_params_1274_);
v___x_1277_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0___redArg(v_params_1274_, v_sz_1276_, v___x_1277_, v___x_1265_);
v___y_1278_ = _res.v0;
v___y_1279_ = _res.v1;
}
if (v___y_1279_ == 0)
{
lean_object* v___y_1281_; lean_object* v___x_1285_; uint8_t v___x_1286_; 
v___x_1285_ = lean_array_get_size(v_decls_1275_);
v___x_1286_ = lean_nat_dec_lt(v___x_1267_, v___x_1285_);
if (v___x_1286_ == 0)
{
lean_dec(v___y_1278_);
lean_dec_ref(v_decls_1275_);
v___y_1281_ = v___x_1268_;
goto v___jp_1280_;
}
else
{
size_t v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = lean_usize_of_nat(v___x_1285_);
v___x_1288_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Closure_run_spec__2(v___y_1278_, v_decls_1275_, v___x_1277_, v___x_1287_, v___x_1268_);
lean_dec_ref(v_decls_1275_);
lean_dec(v___y_1278_);
v___y_1281_ = v___x_1288_;
goto v___jp_1280_;
}
v___jp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; uint8_t v_tag_1284_; 
v___x_1282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1282_, 0, v_params_1274_);
lean_ctor_set(v___x_1282_, 1, v___y_1281_);
v___x_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1283_, 0, v_a_1272_);
lean_ctor_set(v___x_1283_, 1, v___x_1282_);
v_tag_1284_ = 0;
struct lean_results_1 _res = {v___x_1283_, v_tag_1284_};
return _res;
}
}
else
{
uint8_t v_tag_1289_; 
lean_dec_ref(v_decls_1275_);
lean_dec_ref(v_params_1274_);
lean_dec(v_a_1272_);
v_tag_1289_ = 1;
struct lean_results_1 _res = {v___y_1278_, v_tag_1289_};
return _res;
}
}
else
{
lean_object* v_a_1290_; uint8_t v_tag_1291_; 
lean_dec(v___x_1270_);
v_a_1290_ = lean_ctor_get(v___x_1271_, 0);
lean_inc(v_a_1290_);
lean_dec_ref_known(v___x_1271_, 1);
v_tag_1291_ = 1;
struct lean_results_1 _res = {v_a_1290_, v_tag_1291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_run___redArg___boxed(lean_object* v_x_1292_, lean_object* v_inScope_1293_, lean_object* v_abstract_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v_res_1300_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_run___redArg(v_x_1292_, v_inScope_1293_, v_abstract_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_);
v_res_1300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1300_, 0, _res.v0);
}
lean_dec(v_a_1298_);
lean_dec_ref(v_a_1297_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
return v_res_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Closure_run(lean_object* v_00_u03b1_1301_, lean_object* v_x_1302_, lean_object* v_inScope_1303_, lean_object* v_abstract_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_){
_start:
{
return l_Lean_Compiler_LCNF_Closure_run___redArg(v_x_1302_, v_inScope_1303_, v_abstract_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Closure_run___boxed(lean_object* v_00_u03b1_1312_, lean_object* v_x_1313_, lean_object* v_inScope_1314_, lean_object* v_abstract_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_){
_start:
{
lean_object* v_res_1321_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Closure_run(v_00_u03b1_1312_, v_x_1313_, v_inScope_1314_, v_abstract_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_);
v_res_1321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1321_, 0, _res.v0);
}
lean_dec(v_a_1319_);
lean_dec_ref(v_a_1318_);
lean_dec(v_a_1317_);
lean_dec_ref(v_a_1316_);
return v_res_1321_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0(lean_object* v_as_1322_, size_t v_sz_1323_, size_t v_i_1324_, lean_object* v_b_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0___redArg(v_as_1322_, v_sz_1323_, v_i_1324_, v_b_1325_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0___boxed(lean_object* v_as_1333_, lean_object* v_sz_1334_, lean_object* v_i_1335_, lean_object* v_b_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_){
_start:
{
size_t v_sz_boxed_1342_; size_t v_i_boxed_1343_; lean_object* v_res_1344_; 
v_sz_boxed_1342_ = lean_unbox_usize(v_sz_1334_);
lean_dec(v_sz_1334_);
v_i_boxed_1343_ = lean_unbox_usize(v_i_1335_);
lean_dec(v_i_1335_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Closure_run_spec__0(v_as_1333_, v_sz_boxed_1342_, v_i_boxed_1343_, v_b_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
v_res_1344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1344_, 0, _res.v0);
}
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec_ref(v_as_1333_);
return v_res_1344_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1(lean_object* v_00_u03b2_1345_, lean_object* v_k_1346_, lean_object* v_t_1347_){
_start:
{
uint8_t v___x_1348_; 
v___x_1348_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1___redArg(v_k_1346_, v_t_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1___boxed(lean_object* v_00_u03b2_1349_, lean_object* v_k_1350_, lean_object* v_t_1351_){
_start:
{
uint8_t v_res_1352_; lean_object* v_r_1353_; 
v_res_1352_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_Closure_run_spec__1(v_00_u03b2_1349_, v_k_1350_, v_t_1351_);
lean_dec(v_t_1351_);
lean_dec(v_k_1350_);
v_r_1353_ = lean_box(v_res_1352_);
return v_r_1353_;
}
}
lean_object* runtime_initialize_Lean_Util_ForEachExprWhere(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Closure(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_ForEachExprWhere(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Closure(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_ForEachExprWhere(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Closure(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_ForEachExprWhere(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Closure(builtin);
}
#ifdef __cplusplus
}
#endif
