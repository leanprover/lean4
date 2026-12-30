// Lean compiler output
// Module: Lean.Compiler.LCNF.ReduceArity
// Imports: public import Lean.Compiler.LCNF.Internalize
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Param_toArg___redArg(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_eraseParams___redArg(uint8_t, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_saveMono___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkParam(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkForallParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitArg___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitArg___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visit_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_FindUsed_collectUsedParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_FindUsed_visit___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FindUsed_collectUsedParams___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FindUsed_collectUsedParams___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_collectUsedParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_collectUsedParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunImp"};
static const lean_object* l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.Compiler.LCNF.Basic"};
static const lean_object* l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__3;
static const lean_array_object l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__4_value;
static const lean_array_object l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ReduceArity_reduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ReduceArity_reduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__0;
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__1;
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__2;
static const lean_string_object l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__3 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__3_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__4 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_ReduceArity_reduce___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__8(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__3(size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_reduceArity___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_reduceArity___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__1;
static const lean_array_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_dummy"};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__3_value),LEAN_SCALAR_PTR_LITERAL(155, 145, 231, 197, 9, 240, 100, 81)}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__4_value;
static const lean_string_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "lcVoid"};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__5_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__5_value),LEAN_SCALAR_PTR_LITERAL(68, 180, 59, 167, 252, 217, 37, 174)}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__6_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_reduceArity___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__7;
static const lean_string_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_redArg"};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__8_value),LEAN_SCALAR_PTR_LITERAL(174, 35, 1, 83, 6, 52, 87, 186)}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__9_value;
static const lean_string_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__10_value;
static const lean_string_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "reduceArity"};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__11_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__10_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__12_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__11_value),LEAN_SCALAR_PTR_LITERAL(89, 83, 236, 44, 104, 94, 232, 236)}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__12 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__12_value;
static const lean_string_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__13 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__13_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__13_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__14 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__14_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_reduceArity___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__15;
static const lean_string_object l_Lean_Compiler_LCNF_Decl_reduceArity___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = ", used params: "};
static const lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__16 = (const lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__16_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Decl_reduceArity___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___closed__17;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_reduceArity(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4(lean_object*, size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_reduceArity_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_reduceArity_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_reduceArity___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceArity___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_reduceArity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_reduceArity___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Compiler_LCNF_reduceArity___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_reduceArity___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_reduceArity___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__11_value),LEAN_SCALAR_PTR_LITERAL(111, 96, 179, 183, 204, 167, 118, 86)}};
static const lean_object* l_Lean_Compiler_LCNF_reduceArity___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_reduceArity___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_reduceArity___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_reduceArity___closed__1_value),((lean_object*)&l_Lean_Compiler_LCNF_reduceArity___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_reduceArity___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_reduceArity___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_reduceArity = (const lean_object*)&l_Lean_Compiler_LCNF_reduceArity___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__10_value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ReduceArity"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(168, 178, 137, 206, 51, 200, 236, 181)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(129, 159, 68, 131, 252, 164, 71, 68)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(36, 21, 243, 137, 59, 198, 123, 202)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__10_value),LEAN_SCALAR_PTR_LITERAL(14, 5, 205, 56, 180, 134, 217, 66)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(247, 187, 228, 121, 199, 206, 240, 67)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 80, 75, 155, 170, 54, 223, 11)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(247, 148, 104, 136, 58, 140, 43, 122)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(138, 217, 122, 183, 228, 182, 154, 193)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__10_value),LEAN_SCALAR_PTR_LITERAL(88, 65, 191, 26, 52, 74, 82, 47)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(145, 252, 105, 27, 65, 1, 14, 1)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(216, 4, 197, 254, 1, 206, 218, 250)}};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_tail_5_; uint8_t v___x_6_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v___x_6_ = l_Lean_instBEqFVarId_beq(v_key_4_, v_a_1_);
if (v___x_6_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
return v___x_6_;
}
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 0;
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___redArg___boxed(lean_object* v_a_8_, lean_object* v_x_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___redArg(v_a_8_, v_x_9_);
lean_dec(v_x_9_);
lean_dec(v_a_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_12_, lean_object* v_x_13_){
_start:
{
if (!lean_is_scalar(v_x_13_))
{
lean_object* v_key_14_; lean_object* v_value_15_; lean_object* v_tail_16_; lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_39_; 
v_key_14_ = lean_ctor_get(v_x_13_, 0);
v_value_15_ = lean_ctor_get(v_x_13_, 1);
v_tail_16_ = lean_ctor_get(v_x_13_, 2);
v_isSharedCheck_39_ = !lean_is_exclusive(v_x_13_);
if (v_isSharedCheck_39_ == 0)
{
v___x_18_ = v_x_13_;
v_isShared_19_ = v_isSharedCheck_39_;
goto v_resetjp_17_;
}
else
{
lean_inc(v_tail_16_);
lean_inc(v_value_15_);
lean_inc(v_key_14_);
lean_dec(v_x_13_);
v___x_18_ = lean_box(0);
v_isShared_19_ = v_isSharedCheck_39_;
goto v_resetjp_17_;
}
v_resetjp_17_:
{
lean_object* v___x_20_; uint64_t v___x_21_; uint64_t v___x_22_; uint64_t v___x_23_; uint64_t v_fold_24_; uint64_t v___x_25_; uint64_t v___x_26_; uint64_t v___x_27_; size_t v___x_28_; size_t v___x_29_; size_t v___x_30_; size_t v___x_31_; size_t v___x_32_; lean_object* v___x_33_; lean_object* v___x_35_; 
v___x_20_ = lean_array_get_size(v_x_12_);
v___x_21_ = l_Lean_instHashableFVarId_hash(v_key_14_);
v___x_22_ = 32ULL;
v___x_23_ = lean_uint64_shift_right(v___x_21_, v___x_22_);
v_fold_24_ = lean_uint64_xor(v___x_21_, v___x_23_);
v___x_25_ = 16ULL;
v___x_26_ = lean_uint64_shift_right(v_fold_24_, v___x_25_);
v___x_27_ = lean_uint64_xor(v_fold_24_, v___x_26_);
v___x_28_ = lean_uint64_to_usize(v___x_27_);
v___x_29_ = lean_usize_of_nat(v___x_20_);
v___x_30_ = ((size_t)1ULL);
v___x_31_ = lean_usize_sub(v___x_29_, v___x_30_);
v___x_32_ = lean_usize_land(v___x_28_, v___x_31_);
v___x_33_ = lean_array_uget_borrowed(v_x_12_, v___x_32_);
lean_inc(v___x_33_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 2, v___x_33_);
v___x_35_ = v___x_18_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_38_; 
v_reuseFailAlloc_38_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_38_, 0, v_key_14_);
lean_ctor_set(v_reuseFailAlloc_38_, 1, v_value_15_);
lean_ctor_set(v_reuseFailAlloc_38_, 2, v___x_33_);
v___x_35_ = v_reuseFailAlloc_38_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
lean_object* v___x_36_; 
v___x_36_ = lean_array_uset(v_x_12_, v___x_32_, v___x_35_);
v_x_12_ = v___x_36_;
v_x_13_ = v_tail_16_;
goto _start;
}
}
}
else
{
return v_x_12_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3___redArg(lean_object* v_i_40_, lean_object* v_source_41_, lean_object* v_target_42_){
_start:
{
lean_object* v___x_43_; uint8_t v___x_44_; 
v___x_43_ = lean_array_get_size(v_source_41_);
v___x_44_ = lean_nat_dec_lt(v_i_40_, v___x_43_);
if (v___x_44_ == 0)
{
lean_dec_ref(v_source_41_);
lean_dec(v_i_40_);
return v_target_42_;
}
else
{
lean_object* v_xs_45_; lean_object* v_es_46_; lean_object* v___x_47_; lean_object* v_source_48_; lean_object* v_target_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v_xs_45_ = lean_ensure_exclusive_array(v_source_41_);
v_es_46_ = lean_array_fget_borrowed(v_xs_45_, v_i_40_);
v___x_47_ = lean_box(0);
v_source_48_ = lean_array_fset_exclusive_no_dec(v_xs_45_, v_i_40_, v___x_47_);
v_target_49_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3_spec__4___redArg(v_target_42_, v_es_46_);
v___x_50_ = lean_unsigned_to_nat(1u);
v___x_51_ = lean_nat_add(v_i_40_, v___x_50_);
lean_dec(v_i_40_);
v_i_40_ = v___x_51_;
v_source_41_ = v_source_48_;
v_target_42_ = v_target_49_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2___redArg(lean_object* v_data_53_){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v_nbuckets_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_54_ = lean_array_get_size(v_data_53_);
v___x_55_ = lean_unsigned_to_nat(2u);
v_nbuckets_56_ = lean_nat_mul(v___x_54_, v___x_55_);
v___x_57_ = lean_unsigned_to_nat(0u);
v___x_58_ = lean_box(0);
v___x_59_ = lean_mk_array(v_nbuckets_56_, v___x_58_);
v___x_60_ = lean_array_propagate_mark(v_data_53_, v___x_59_);
v___x_61_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3___redArg(v___x_57_, v_data_53_, v___x_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1___redArg(lean_object* v_m_62_, lean_object* v_a_63_, lean_object* v_b_64_){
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
v___x_81_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___redArg(v_a_63_, v_bkt_80_);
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
v_val_95_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2___redArg(v_buckets_x27_88_);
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
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0___redArg(lean_object* v_k_105_, lean_object* v_t_106_){
_start:
{
if (!lean_is_scalar(v_t_106_))
{
lean_object* v_k_107_; lean_object* v_l_108_; lean_object* v_r_109_; uint8_t v___x_110_; 
v_k_107_ = lean_ctor_get(v_t_106_, 1);
v_l_108_ = lean_ctor_get(v_t_106_, 3);
v_r_109_ = lean_ctor_get(v_t_106_, 4);
v___x_110_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_105_, v_k_107_);
switch(v___x_110_)
{
case 0:
{
v_t_106_ = v_l_108_;
goto _start;
}
case 1:
{
uint8_t v___x_112_; 
v___x_112_ = 1;
return v___x_112_;
}
case 2:
{
v_t_106_ = v_r_109_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_114_; 
v___x_114_ = 0;
return v___x_114_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0___redArg___boxed(lean_object* v_k_115_, lean_object* v_t_116_){
_start:
{
uint8_t v_res_117_; lean_object* v_r_118_; 
v_res_117_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0___redArg(v_k_115_, v_t_116_);
lean_dec(v_t_116_);
lean_dec(v_k_115_);
v_r_118_ = lean_box(v_res_117_);
return v_r_118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(lean_object* v_fvarId_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
lean_object* v_params_123_; uint8_t v___x_124_; 
v_params_123_ = lean_ctor_get(v_a_120_, 1);
v___x_124_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0___redArg(v_fvarId_119_, v_params_123_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; uint8_t v_tag_126_; 
lean_dec(v_fvarId_119_);
v___x_125_ = lean_box(0);
v_tag_126_ = 0;
struct lean_results_1 _res = {v___x_125_, v_tag_126_};
return _res;
}
else
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; uint8_t v_tag_131_; 
v___x_127_ = lean_st_ref_take(v_a_121_);
v___x_128_ = lean_box(0);
v___x_129_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1___redArg(v___x_127_, v_fvarId_119_, v___x_128_);
v___x_130_ = lean_st_ref_put(v_a_121_, v___x_129_);
v_tag_131_ = 0;
struct lean_results_1 _res = {v___x_128_, v_tag_131_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg___boxed(lean_object* v_fvarId_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(v_fvarId_132_, v_a_133_, v_a_134_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
return v_res_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitFVar(lean_object* v_fvarId_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_){
_start:
{
return l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(v_fvarId_137_, v_a_138_, v_a_139_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitFVar___boxed(lean_object* v_fvarId_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitFVar(v_fvarId_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v_a_153_);
lean_dec_ref(v_a_152_);
lean_dec(v_a_151_);
lean_dec_ref(v_a_150_);
lean_dec(v_a_149_);
lean_dec_ref(v_a_148_);
return v_res_155_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0(lean_object* v_00_u03b2_156_, lean_object* v_k_157_, lean_object* v_t_158_){
_start:
{
uint8_t v___x_159_; 
v___x_159_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0___redArg(v_k_157_, v_t_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0___boxed(lean_object* v_00_u03b2_160_, lean_object* v_k_161_, lean_object* v_t_162_){
_start:
{
uint8_t v_res_163_; lean_object* v_r_164_; 
v_res_163_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__0(v_00_u03b2_160_, v_k_161_, v_t_162_);
lean_dec(v_t_162_);
lean_dec(v_k_161_);
v_r_164_ = lean_box(v_res_163_);
return v_r_164_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1(lean_object* v_00_u03b2_165_, lean_object* v_m_166_, lean_object* v_a_167_, lean_object* v_b_168_){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1___redArg(v_m_166_, v_a_167_, v_b_168_);
return v___x_169_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1(lean_object* v_00_u03b2_170_, lean_object* v_a_171_, lean_object* v_x_172_){
_start:
{
uint8_t v___x_173_; 
v___x_173_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___redArg(v_a_171_, v_x_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___boxed(lean_object* v_00_u03b2_174_, lean_object* v_a_175_, lean_object* v_x_176_){
_start:
{
uint8_t v_res_177_; lean_object* v_r_178_; 
v_res_177_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1(v_00_u03b2_174_, v_a_175_, v_x_176_);
lean_dec(v_x_176_);
lean_dec(v_a_175_);
v_r_178_ = lean_box(v_res_177_);
return v_r_178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2(lean_object* v_00_u03b2_179_, lean_object* v_data_180_){
_start:
{
lean_object* v___x_181_; 
v___x_181_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2___redArg(v_data_180_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_182_, lean_object* v_i_183_, lean_object* v_source_184_, lean_object* v_target_185_){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3___redArg(v_i_183_, v_source_184_, v_target_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_187_, lean_object* v_x_188_, lean_object* v_x_189_){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__2_spec__3_spec__4___redArg(v_x_188_, v_x_189_);
return v___x_190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitArg___redArg(lean_object* v_arg_191_, lean_object* v_a_192_, lean_object* v_a_193_){
_start:
{
if (lean_obj_tag(v_arg_191_) == 1)
{
lean_object* v_fvarId_195_; 
v_fvarId_195_ = lean_ctor_get(v_arg_191_, 0);
lean_inc(v_fvarId_195_);
lean_dec_ref_known(v_arg_191_, 1);
return l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(v_fvarId_195_, v_a_192_, v_a_193_);
}
else
{
lean_object* v___x_198_; uint8_t v_tag_199_; 
lean_dec(v_arg_191_);
v___x_198_ = lean_box(0);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitArg___redArg___boxed(lean_object* v_arg_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_){
_start:
{
lean_object* v_res_204_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitArg___redArg(v_arg_200_, v_a_201_, v_a_202_);
v_res_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_204_, 0, _res.v0);
}
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
return v_res_204_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitArg(lean_object* v_arg_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_){
_start:
{
return l_Lean_Compiler_LCNF_FindUsed_visitArg___redArg(v_arg_205_, v_a_206_, v_a_207_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitArg___boxed(lean_object* v_arg_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitArg(v_arg_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
lean_dec(v_a_217_);
lean_dec_ref(v_a_216_);
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1___redArg(lean_object* v_as_224_, size_t v_sz_225_, size_t v_i_226_, lean_object* v_b_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
lean_object* v_a_232_; uint8_t v___x_237_; 
v___x_237_ = lean_usize_dec_lt(v_i_226_, v_sz_225_);
if (v___x_237_ == 0)
{
uint8_t v_tag_238_; 
v_tag_238_ = 0;
struct lean_results_1 _res = {v_b_227_, v_tag_238_};
return _res;
}
else
{
lean_object* v_array_239_; lean_object* v_start_240_; lean_object* v_stop_241_; uint8_t v___x_242_; 
v_array_239_ = lean_ctor_get(v_b_227_, 0);
v_start_240_ = lean_ctor_get(v_b_227_, 1);
v_stop_241_ = lean_ctor_get(v_b_227_, 2);
v___x_242_ = lean_nat_dec_lt(v_start_240_, v_stop_241_);
if (v___x_242_ == 0)
{
uint8_t v_tag_243_; 
v_tag_243_ = 0;
struct lean_results_1 _res = {v_b_227_, v_tag_243_};
return _res;
}
else
{
lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_260_; 
lean_inc(v_stop_241_);
lean_inc(v_start_240_);
lean_inc_ref(v_array_239_);
v_isSharedCheck_260_ = !lean_is_exclusive(v_b_227_);
if (v_isSharedCheck_260_ == 0)
{
lean_object* v_unused_261_; lean_object* v_unused_262_; lean_object* v_unused_263_; 
v_unused_261_ = lean_ctor_get(v_b_227_, 2);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_b_227_, 1);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_b_227_, 0);
lean_dec(v_unused_263_);
v___x_245_ = v_b_227_;
v_isShared_246_ = v_isSharedCheck_260_;
goto v_resetjp_244_;
}
else
{
lean_dec(v_b_227_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_260_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_251_; 
v___x_247_ = lean_array_fget(v_array_239_, v_start_240_);
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = lean_nat_add(v_start_240_, v___x_248_);
lean_dec(v_start_240_);
if (v_isShared_246_ == 0)
{
lean_ctor_set(v___x_245_, 1, v___x_249_);
v___x_251_ = v___x_245_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_array_239_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v___x_249_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_stop_241_);
v___x_251_ = v_reuseFailAlloc_259_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
if (lean_obj_tag(v___x_247_) == 1)
{
lean_object* v_fvarId_252_; lean_object* v_a_253_; lean_object* v_fvarId_254_; uint8_t v___x_255_; 
v_fvarId_252_ = lean_ctor_get(v___x_247_, 0);
lean_inc(v_fvarId_252_);
lean_dec_ref_known(v___x_247_, 1);
v_a_253_ = lean_array_uget_borrowed(v_as_224_, v_i_226_);
v_fvarId_254_ = lean_ctor_get(v_a_253_, 0);
v___x_255_ = l_Lean_instBEqFVarId_beq(v_fvarId_252_, v_fvarId_254_);
if (v___x_255_ == 0)
{
lean_object* v___y_256_; uint8_t v___y_257_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(v_fvarId_252_, v___y_228_, v___y_229_);
v___y_256_ = _res.v0;
v___y_257_ = _res.v1;
}
if (v___y_257_ == 0)
{
lean_dec(v___y_256_);
v_a_232_ = v___x_251_;
goto v___jp_231_;
}
else
{
uint8_t v_tag_258_; 
lean_dec_ref(v___x_251_);
v_tag_258_ = 1;
struct lean_results_1 _res = {v___y_256_, v_tag_258_};
return _res;
}
}
else
{
lean_dec(v_fvarId_252_);
v_a_232_ = v___x_251_;
goto v___jp_231_;
}
}
else
{
lean_dec(v___x_247_);
v_a_232_ = v___x_251_;
goto v___jp_231_;
}
}
}
}
}
v___jp_231_:
{
size_t v___x_233_; size_t v___x_234_; 
v___x_233_ = ((size_t)1ULL);
v___x_234_ = lean_usize_add(v_i_226_, v___x_233_);
v_i_226_ = v___x_234_;
v_b_227_ = v_a_232_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1___redArg___boxed(lean_object* v_as_264_, lean_object* v_sz_265_, lean_object* v_i_266_, lean_object* v_b_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_){
_start:
{
size_t v_sz_boxed_271_; size_t v_i_boxed_272_; lean_object* v_res_273_; 
v_sz_boxed_271_ = lean_unbox_usize(v_sz_265_);
lean_dec(v_sz_265_);
v_i_boxed_272_ = lean_unbox_usize(v_i_266_);
lean_dec(v_i_266_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1___redArg(v_as_264_, v_sz_boxed_271_, v_i_boxed_272_, v_b_267_, v___y_268_, v___y_269_);
v_res_273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_273_, 0, _res.v0);
}
lean_dec(v___y_269_);
lean_dec_ref(v___y_268_);
lean_dec_ref(v_as_264_);
return v_res_273_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3___redArg(lean_object* v_a_274_, lean_object* v_b_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v_array_279_; lean_object* v_start_280_; lean_object* v_stop_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_299_; 
v_array_279_ = lean_ctor_get(v_a_274_, 0);
v_start_280_ = lean_ctor_get(v_a_274_, 1);
v_stop_281_ = lean_ctor_get(v_a_274_, 2);
v_isSharedCheck_299_ = !lean_is_exclusive(v_a_274_);
if (v_isSharedCheck_299_ == 0)
{
v___x_283_ = v_a_274_;
v_isShared_284_ = v_isSharedCheck_299_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_stop_281_);
lean_inc(v_start_280_);
lean_inc(v_array_279_);
lean_dec(v_a_274_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_299_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
uint8_t v___x_285_; 
v___x_285_ = lean_nat_dec_lt(v_start_280_, v_stop_281_);
if (v___x_285_ == 0)
{
uint8_t v_tag_286_; 
lean_del_object(v___x_283_);
lean_dec(v_stop_281_);
lean_dec(v_start_280_);
lean_dec_ref(v_array_279_);
v_tag_286_ = 0;
struct lean_results_1 _res = {v_b_275_, v_tag_286_};
return _res;
}
else
{
lean_object* v___x_287_; lean_object* v_fvarId_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_293_; 
v___x_287_ = lean_array_fget_borrowed(v_array_279_, v_start_280_);
v_fvarId_288_ = lean_ctor_get(v___x_287_, 0);
lean_inc(v_fvarId_288_);
v___x_289_ = lean_box(0);
v___x_290_ = lean_unsigned_to_nat(1u);
v___x_291_ = lean_nat_add(v_start_280_, v___x_290_);
lean_dec(v_start_280_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 1, v___x_291_);
v___x_293_ = v___x_283_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v_array_279_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v___x_291_);
lean_ctor_set(v_reuseFailAlloc_298_, 2, v_stop_281_);
v___x_293_ = v_reuseFailAlloc_298_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
lean_object* v___y_294_; uint8_t v___y_295_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(v_fvarId_288_, v___y_276_, v___y_277_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
if (v___y_295_ == 0)
{
lean_dec(v___y_294_);
v_a_274_ = v___x_293_;
v_b_275_ = v___x_289_;
goto _start;
}
else
{
lean_dec_ref(v___x_293_);
struct lean_results_1 _res = {v___y_294_, v___y_295_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3___redArg___boxed(lean_object* v_a_300_, lean_object* v_b_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
lean_object* v_res_305_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3___redArg(v_a_300_, v_b_301_, v___y_302_, v___y_303_);
v_res_305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_305_, 0, _res.v0);
}
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___redArg(lean_object* v_as_306_, size_t v_i_307_, size_t v_stop_308_, lean_object* v_b_309_, lean_object* v___y_310_, lean_object* v___y_311_){
_start:
{
uint8_t v___x_313_; 
v___x_313_ = lean_usize_dec_eq(v_i_307_, v_stop_308_);
if (v___x_313_ == 0)
{
lean_object* v___x_314_; lean_object* v___y_315_; uint8_t v___y_316_; 
v___x_314_ = lean_array_uget_borrowed(v_as_306_, v_i_307_);
lean_inc(v___x_314_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitArg___redArg(v___x_314_, v___y_310_, v___y_311_);
v___y_315_ = _res.v0;
v___y_316_ = _res.v1;
}
if (v___y_316_ == 0)
{
size_t v___x_317_; size_t v___x_318_; 
v___x_317_ = ((size_t)1ULL);
v___x_318_ = lean_usize_add(v_i_307_, v___x_317_);
v_i_307_ = v___x_318_;
v_b_309_ = v___y_315_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_315_, v___y_316_};
return _res;
}
}
else
{
uint8_t v_tag_321_; 
v_tag_321_ = 0;
struct lean_results_1 _res = {v_b_309_, v_tag_321_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___redArg___boxed(lean_object* v_as_322_, lean_object* v_i_323_, lean_object* v_stop_324_, lean_object* v_b_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_){
_start:
{
size_t v_i_boxed_329_; size_t v_stop_boxed_330_; lean_object* v_res_331_; 
v_i_boxed_329_ = lean_unbox_usize(v_i_323_);
lean_dec(v_i_323_);
v_stop_boxed_330_ = lean_unbox_usize(v_stop_324_);
lean_dec(v_stop_324_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___redArg(v_as_322_, v_i_boxed_329_, v_stop_boxed_330_, v_b_325_, v___y_326_, v___y_327_);
v_res_331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_331_, 0, _res.v0);
}
lean_dec(v___y_327_);
lean_dec_ref(v___y_326_);
lean_dec_ref(v_as_322_);
return v_res_331_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2___redArg(lean_object* v_a_332_, lean_object* v_b_333_, lean_object* v___y_334_, lean_object* v___y_335_){
_start:
{
lean_object* v_array_337_; lean_object* v_start_338_; lean_object* v_stop_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_356_; 
v_array_337_ = lean_ctor_get(v_a_332_, 0);
v_start_338_ = lean_ctor_get(v_a_332_, 1);
v_stop_339_ = lean_ctor_get(v_a_332_, 2);
v_isSharedCheck_356_ = !lean_is_exclusive(v_a_332_);
if (v_isSharedCheck_356_ == 0)
{
v___x_341_ = v_a_332_;
v_isShared_342_ = v_isSharedCheck_356_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_stop_339_);
lean_inc(v_start_338_);
lean_inc(v_array_337_);
lean_dec(v_a_332_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_356_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
uint8_t v___x_343_; 
v___x_343_ = lean_nat_dec_lt(v_start_338_, v_stop_339_);
if (v___x_343_ == 0)
{
uint8_t v_tag_344_; 
lean_del_object(v___x_341_);
lean_dec(v_stop_339_);
lean_dec(v_start_338_);
lean_dec_ref(v_array_337_);
v_tag_344_ = 0;
struct lean_results_1 _res = {v_b_333_, v_tag_344_};
return _res;
}
else
{
lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_349_; 
v___x_345_ = lean_box(0);
v___x_346_ = lean_unsigned_to_nat(1u);
v___x_347_ = lean_nat_add(v_start_338_, v___x_346_);
lean_inc_ref(v_array_337_);
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 1, v___x_347_);
v___x_349_ = v___x_341_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_array_337_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_355_, 2, v_stop_339_);
v___x_349_ = v_reuseFailAlloc_355_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
lean_object* v___x_350_; lean_object* v___y_351_; uint8_t v___y_352_; 
v___x_350_ = lean_array_fget(v_array_337_, v_start_338_);
lean_dec(v_start_338_);
lean_dec_ref(v_array_337_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitArg___redArg(v___x_350_, v___y_334_, v___y_335_);
v___y_351_ = _res.v0;
v___y_352_ = _res.v1;
}
if (v___y_352_ == 0)
{
lean_dec(v___y_351_);
v_a_332_ = v___x_349_;
v_b_333_ = v___x_345_;
goto _start;
}
else
{
lean_dec_ref(v___x_349_);
struct lean_results_1 _res = {v___y_351_, v___y_352_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2___redArg___boxed(lean_object* v_a_357_, lean_object* v_b_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_){
_start:
{
lean_object* v_res_362_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2___redArg(v_a_357_, v_b_358_, v___y_359_, v___y_360_);
v_res_362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_362_, 0, _res.v0);
}
lean_dec(v___y_360_);
lean_dec_ref(v___y_359_);
return v_res_362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visitLetValue(lean_object* v_e_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_){
_start:
{
switch(lean_obj_tag(v_e_363_))
{
case 2:
{
lean_object* v_struct_371_; 
v_struct_371_ = lean_ctor_get(v_e_363_, 2);
lean_inc(v_struct_371_);
lean_dec_ref_known(v_e_363_, 3);
return l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(v_struct_371_, v_a_364_, v_a_365_);
}
case 3:
{
lean_object* v_decl_374_; lean_object* v_toSignature_375_; lean_object* v_declName_376_; lean_object* v_args_377_; lean_object* v_name_378_; lean_object* v_params_379_; lean_object* v___y_381_; lean_object* v_lower_382_; lean_object* v_upper_383_; uint8_t v___x_388_; 
v_decl_374_ = lean_ctor_get(v_a_364_, 0);
v_toSignature_375_ = lean_ctor_get(v_decl_374_, 0);
v_declName_376_ = lean_ctor_get(v_e_363_, 0);
lean_inc(v_declName_376_);
v_args_377_ = lean_ctor_get(v_e_363_, 2);
lean_inc_ref(v_args_377_);
lean_dec_ref_known(v_e_363_, 3);
v_name_378_ = lean_ctor_get(v_toSignature_375_, 0);
v_params_379_ = lean_ctor_get(v_toSignature_375_, 3);
v___x_388_ = lean_name_eq(v_declName_376_, v_name_378_);
lean_dec(v_declName_376_);
if (v___x_388_ == 0)
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; uint8_t v___x_392_; 
v___x_389_ = lean_unsigned_to_nat(0u);
v___x_390_ = lean_array_get_size(v_args_377_);
v___x_391_ = lean_box(0);
v___x_392_ = lean_nat_dec_lt(v___x_389_, v___x_390_);
if (v___x_392_ == 0)
{
uint8_t v_tag_393_; 
lean_dec_ref(v_args_377_);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_391_, v_tag_393_};
return _res;
}
else
{
size_t v___x_394_; size_t v___x_395_; lean_object* v___y_396_; uint8_t v___y_397_; 
v___x_394_ = ((size_t)0ULL);
v___x_395_ = lean_usize_of_nat(v___x_390_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___redArg(v_args_377_, v___x_394_, v___x_395_, v___x_391_, v_a_364_, v_a_365_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
lean_dec_ref(v_args_377_);
struct lean_results_1 _res = {v___y_396_, v___y_397_};
return _res;
}
}
else
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; size_t v_sz_401_; size_t v___x_402_; lean_object* v___y_403_; uint8_t v___y_404_; 
v___x_398_ = lean_unsigned_to_nat(0u);
v___x_399_ = lean_array_get_size(v_args_377_);
lean_inc_ref(v_args_377_);
v___x_400_ = l_Array_toSubarray___redArg(v_args_377_, v___x_398_, v___x_399_);
v_sz_401_ = lean_array_size(v_params_379_);
v___x_402_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1___redArg(v_params_379_, v_sz_401_, v___x_402_, v___x_400_, v_a_364_, v_a_365_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
if (v___y_404_ == 0)
{
lean_object* v_lower_406_; lean_object* v_upper_407_; lean_object* v___x_414_; uint8_t v___x_415_; 
lean_dec(v___y_403_);
v___x_414_ = lean_array_get_size(v_params_379_);
v___x_415_ = lean_nat_dec_le(v___x_414_, v___x_398_);
if (v___x_415_ == 0)
{
v_lower_406_ = v___x_414_;
v_upper_407_ = v___x_399_;
goto v___jp_405_;
}
else
{
v_lower_406_ = v___x_398_;
v_upper_407_ = v___x_399_;
goto v___jp_405_;
}
v___jp_405_:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___y_410_; uint8_t v___y_411_; 
v___x_408_ = l_Array_toSubarray___redArg(v_args_377_, v_lower_406_, v_upper_407_);
v___x_409_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2___redArg(v___x_408_, v___x_409_, v_a_364_, v_a_365_);
v___y_410_ = _res.v0;
v___y_411_ = _res.v1;
}
if (v___y_411_ == 0)
{
lean_object* v___x_412_; uint8_t v___x_413_; 
lean_dec(v___y_410_);
v___x_412_ = lean_array_get_size(v_params_379_);
v___x_413_ = lean_nat_dec_le(v___x_399_, v___x_398_);
if (v___x_413_ == 0)
{
v___y_381_ = v___x_409_;
v_lower_382_ = v___x_399_;
v_upper_383_ = v___x_412_;
goto v___jp_380_;
}
else
{
v___y_381_ = v___x_409_;
v_lower_382_ = v___x_398_;
v_upper_383_ = v___x_412_;
goto v___jp_380_;
}
}
else
{
struct lean_results_1 _res = {v___y_410_, v___y_411_};
return _res;
}
}
}
else
{
uint8_t v_tag_416_; 
lean_dec_ref(v_args_377_);
v_tag_416_ = 1;
struct lean_results_1 _res = {v___y_403_, v_tag_416_};
return _res;
}
}
v___jp_380_:
{
lean_object* v___x_384_; lean_object* v___y_385_; uint8_t v___y_386_; 
lean_inc_ref(v_params_379_);
v___x_384_ = l_Array_toSubarray___redArg(v_params_379_, v_lower_382_, v_upper_383_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3___redArg(v___x_384_, v___y_381_, v_a_364_, v_a_365_);
v___y_385_ = _res.v0;
v___y_386_ = _res.v1;
}
if (v___y_386_ == 0)
{
uint8_t v_tag_387_; 
lean_dec(v___y_385_);
v_tag_387_ = 0;
struct lean_results_1 _res = {v___y_381_, v_tag_387_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_385_, v___y_386_};
return _res;
}
}
}
case 4:
{
lean_object* v_fvarId_417_; lean_object* v_args_418_; lean_object* v___y_419_; uint8_t v___y_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; uint8_t v___x_424_; 
v_fvarId_417_ = lean_ctor_get(v_e_363_, 0);
lean_inc(v_fvarId_417_);
v_args_418_ = lean_ctor_get(v_e_363_, 1);
lean_inc_ref(v_args_418_);
lean_dec_ref_known(v_e_363_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(v_fvarId_417_, v_a_364_, v_a_365_);
v___y_419_ = _res.v0;
v___y_420_ = _res.v1;
}
lean_dec(v___y_419_);
v___x_421_ = lean_unsigned_to_nat(0u);
v___x_422_ = lean_array_get_size(v_args_418_);
v___x_423_ = lean_box(0);
v___x_424_ = lean_nat_dec_lt(v___x_421_, v___x_422_);
if (v___x_424_ == 0)
{
uint8_t v_tag_425_; 
lean_dec_ref(v_args_418_);
v_tag_425_ = 0;
struct lean_results_1 _res = {v___x_423_, v_tag_425_};
return _res;
}
else
{
size_t v___x_426_; size_t v___x_427_; lean_object* v___y_428_; uint8_t v___y_429_; 
v___x_426_ = ((size_t)0ULL);
v___x_427_ = lean_usize_of_nat(v___x_422_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___redArg(v_args_418_, v___x_426_, v___x_427_, v___x_423_, v_a_364_, v_a_365_);
v___y_428_ = _res.v0;
v___y_429_ = _res.v1;
}
lean_dec_ref(v_args_418_);
struct lean_results_1 _res = {v___y_428_, v___y_429_};
return _res;
}
}
default: 
{
lean_object* v___x_430_; uint8_t v_tag_431_; 
lean_dec(v_e_363_);
v___x_430_ = lean_box(0);
v_tag_431_ = 0;
struct lean_results_1 _res = {v___x_430_, v_tag_431_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visitLetValue___boxed(lean_object* v_e_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_res_440_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitLetValue(v_e_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_);
v_res_440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_440_, 0, _res.v0);
}
lean_dec(v_a_438_);
lean_dec_ref(v_a_437_);
lean_dec(v_a_436_);
lean_dec_ref(v_a_435_);
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
return v_res_440_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0(lean_object* v_as_441_, size_t v_i_442_, size_t v_stop_443_, lean_object* v_b_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___redArg(v_as_441_, v_i_442_, v_stop_443_, v_b_444_, v___y_445_, v___y_446_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___boxed(lean_object* v_as_454_, lean_object* v_i_455_, lean_object* v_stop_456_, lean_object* v_b_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
size_t v_i_boxed_465_; size_t v_stop_boxed_466_; lean_object* v_res_467_; 
v_i_boxed_465_ = lean_unbox_usize(v_i_455_);
lean_dec(v_i_455_);
v_stop_boxed_466_ = lean_unbox_usize(v_stop_456_);
lean_dec(v_stop_456_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0(v_as_454_, v_i_boxed_465_, v_stop_boxed_466_, v_b_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v_res_467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_467_, 0, _res.v0);
}
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec_ref(v_as_454_);
return v_res_467_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1(lean_object* v_as_468_, size_t v_sz_469_, size_t v_i_470_, lean_object* v_b_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1___redArg(v_as_468_, v_sz_469_, v_i_470_, v_b_471_, v___y_472_, v___y_473_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1___boxed(lean_object* v_as_481_, lean_object* v_sz_482_, lean_object* v_i_483_, lean_object* v_b_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
size_t v_sz_boxed_492_; size_t v_i_boxed_493_; lean_object* v_res_494_; 
v_sz_boxed_492_ = lean_unbox_usize(v_sz_482_);
lean_dec(v_sz_482_);
v_i_boxed_493_ = lean_unbox_usize(v_i_483_);
lean_dec(v_i_483_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__1(v_as_481_, v_sz_boxed_492_, v_i_boxed_493_, v_b_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v_res_494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_494_, 0, _res.v0);
}
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
lean_dec_ref(v___y_485_);
lean_dec_ref(v_as_481_);
return v_res_494_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2(lean_object* v_inst_495_, lean_object* v_R_496_, lean_object* v_a_497_, lean_object* v_b_498_, lean_object* v_c_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2___redArg(v_a_497_, v_b_498_, v___y_500_, v___y_501_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2___boxed(lean_object* v_inst_509_, lean_object* v_R_510_, lean_object* v_a_511_, lean_object* v_b_512_, lean_object* v_c_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_){
_start:
{
lean_object* v_res_521_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__2(v_inst_509_, v_R_510_, v_a_511_, v_b_512_, v_c_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_);
v_res_521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_521_, 0, _res.v0);
}
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
return v_res_521_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3(lean_object* v_inst_522_, lean_object* v_R_523_, lean_object* v_a_524_, lean_object* v_b_525_, lean_object* v_c_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3___redArg(v_a_524_, v_b_525_, v___y_527_, v___y_528_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3___boxed(lean_object* v_inst_536_, lean_object* v_R_537_, lean_object* v_a_538_, lean_object* v_b_539_, lean_object* v_c_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
lean_object* v_res_548_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__3(v_inst_536_, v_R_537_, v_a_538_, v_b_539_, v_c_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_);
v_res_548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_548_, 0, _res.v0);
}
lean_dec(v___y_546_);
lean_dec_ref(v___y_545_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
lean_dec(v___y_542_);
lean_dec_ref(v___y_541_);
return v_res_548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_visit(lean_object* v_code_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_){
_start:
{
lean_object* v_decl_558_; lean_object* v_k_559_; lean_object* v___y_560_; lean_object* v___y_561_; lean_object* v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; lean_object* v___y_565_; 
switch(lean_ptr_tag(v_code_549_))
{
case 0:
{
lean_object* v_decl_571_; lean_object* v_k_572_; lean_object* v_value_573_; lean_object* v___y_574_; uint8_t v___y_575_; 
v_decl_571_ = lean_ctor_get(v_code_549_, 0);
lean_inc_ref(v_decl_571_);
v_k_572_ = lean_ctor_get(v_code_549_, 1);
lean_inc_ref(v_k_572_);
lean_dec_ref_known(v_code_549_, 2);
v_value_573_ = lean_ctor_get(v_decl_571_, 3);
lean_inc(v_value_573_);
lean_dec_ref(v_decl_571_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitLetValue(v_value_573_, v_a_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
v___y_574_ = _res.v0;
v___y_575_ = _res.v1;
}
if (v___y_575_ == 0)
{
lean_dec(v___y_574_);
v_code_549_ = v_k_572_;
goto _start;
}
else
{
lean_dec_ref(v_k_572_);
struct lean_results_1 _res = {v___y_574_, v___y_575_};
return _res;
}
}
case 3:
{
lean_object* v_args_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v___x_582_; 
v_args_578_ = lean_ctor_get(v_code_549_, 1);
lean_inc_ref(v_args_578_);
lean_dec_ref_known(v_code_549_, 2);
v___x_579_ = lean_unsigned_to_nat(0u);
v___x_580_ = lean_array_get_size(v_args_578_);
v___x_581_ = lean_box(0);
v___x_582_ = lean_nat_dec_lt(v___x_579_, v___x_580_);
if (v___x_582_ == 0)
{
uint8_t v_tag_583_; 
lean_dec_ref(v_args_578_);
v_tag_583_ = 0;
struct lean_results_1 _res = {v___x_581_, v_tag_583_};
return _res;
}
else
{
size_t v___x_584_; size_t v___x_585_; lean_object* v___y_586_; uint8_t v___y_587_; 
v___x_584_ = ((size_t)0ULL);
v___x_585_ = lean_usize_of_nat(v___x_580_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visitLetValue_spec__0___redArg(v_args_578_, v___x_584_, v___x_585_, v___x_581_, v_a_550_, v_a_551_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
lean_dec_ref(v_args_578_);
struct lean_results_1 _res = {v___y_586_, v___y_587_};
return _res;
}
}
case 4:
{
lean_object* v_cases_588_; lean_object* v_discr_589_; lean_object* v_alts_590_; lean_object* v___y_591_; uint8_t v___y_592_; 
v_cases_588_ = lean_ctor_get(v_code_549_, 0);
lean_inc_ref(v_cases_588_);
lean_dec_ref_known(v_code_549_, 1);
v_discr_589_ = lean_ctor_get(v_cases_588_, 2);
lean_inc(v_discr_589_);
v_alts_590_ = lean_ctor_get(v_cases_588_, 3);
lean_inc_ref(v_alts_590_);
lean_dec_ref(v_cases_588_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(v_discr_589_, v_a_550_, v_a_551_);
v___y_591_ = _res.v0;
v___y_592_ = _res.v1;
}
if (v___y_592_ == 0)
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; uint8_t v___x_596_; 
lean_dec(v___y_591_);
v___x_593_ = lean_unsigned_to_nat(0u);
v___x_594_ = lean_array_get_size(v_alts_590_);
v___x_595_ = lean_box(0);
v___x_596_ = lean_nat_dec_lt(v___x_593_, v___x_594_);
if (v___x_596_ == 0)
{
uint8_t v_tag_597_; 
lean_dec_ref(v_alts_590_);
v_tag_597_ = 0;
struct lean_results_1 _res = {v___x_595_, v_tag_597_};
return _res;
}
else
{
size_t v___x_598_; size_t v___x_599_; lean_object* v___y_600_; uint8_t v___y_601_; 
v___x_598_ = ((size_t)0ULL);
v___x_599_ = lean_usize_of_nat(v___x_594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visit_spec__0(v_alts_590_, v___x_598_, v___x_599_, v___x_595_, v_a_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_);
v___y_600_ = _res.v0;
v___y_601_ = _res.v1;
}
lean_dec_ref(v_alts_590_);
struct lean_results_1 _res = {v___y_600_, v___y_601_};
return _res;
}
}
else
{
lean_dec_ref(v_alts_590_);
struct lean_results_1 _res = {v___y_591_, v___y_592_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_602_; 
v_fvarId_602_ = lean_ctor_get(v_code_549_, 0);
lean_inc(v_fvarId_602_);
lean_dec_ref_known(v_code_549_, 1);
return l_Lean_Compiler_LCNF_FindUsed_visitFVar___redArg(v_fvarId_602_, v_a_550_, v_a_551_);
}
case 6:
{
lean_object* v___x_605_; uint8_t v_tag_606_; 
lean_dec_ref_known(v_code_549_, 1);
v___x_605_ = lean_box(0);
v_tag_606_ = 0;
struct lean_results_1 _res = {v___x_605_, v_tag_606_};
return _res;
}
default: 
{
lean_object* v_decl_607_; lean_object* v_k_608_; 
v_decl_607_ = lean_ctor_get(v_code_549_, 0);
lean_inc_ref(v_decl_607_);
v_k_608_ = lean_ctor_get(v_code_549_, 1);
lean_inc_ref(v_k_608_);
lean_dec_ref(v_code_549_);
v_decl_558_ = v_decl_607_;
v_k_559_ = v_k_608_;
v___y_560_ = v_a_550_;
v___y_561_ = v_a_551_;
v___y_562_ = v_a_552_;
v___y_563_ = v_a_553_;
v___y_564_ = v_a_554_;
v___y_565_ = v_a_555_;
goto v___jp_557_;
}
}
v___jp_557_:
{
lean_object* v_value_566_; lean_object* v___y_567_; uint8_t v___y_568_; 
v_value_566_ = lean_ctor_get(v_decl_558_, 4);
lean_inc_ref(v_value_566_);
lean_dec_ref(v_decl_558_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visit(v_value_566_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
lean_dec(v___y_567_);
v_code_549_ = v_k_559_;
v_a_550_ = v___y_560_;
v_a_551_ = v___y_561_;
v_a_552_ = v___y_562_;
v_a_553_ = v___y_563_;
v_a_554_ = v___y_564_;
v_a_555_ = v___y_565_;
goto _start;
}
else
{
lean_dec_ref(v_k_559_);
struct lean_results_1 _res = {v___y_567_, v___y_568_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visit_spec__0(lean_object* v_as_609_, size_t v_i_610_, size_t v_stop_611_, lean_object* v_b_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v___y_621_; uint8_t v___x_628_; 
v___x_628_ = lean_usize_dec_eq(v_i_610_, v_stop_611_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; 
v___x_629_ = lean_array_uget_borrowed(v_as_609_, v_i_610_);
switch(lean_obj_tag(v___x_629_))
{
case 0:
{
lean_object* v_code_630_; 
v_code_630_ = lean_ctor_get(v___x_629_, 2);
lean_inc_ref(v_code_630_);
v___y_621_ = v_code_630_;
goto v___jp_620_;
}
case 1:
{
lean_object* v_code_631_; 
v_code_631_ = lean_ctor_get(v___x_629_, 1);
lean_inc_ref(v_code_631_);
v___y_621_ = v_code_631_;
goto v___jp_620_;
}
case 2:
{
lean_object* v_code_632_; 
v_code_632_ = lean_ctor_get(v___x_629_, 0);
lean_inc_ref(v_code_632_);
v___y_621_ = v_code_632_;
goto v___jp_620_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_633_; 
v_tag_633_ = 0;
struct lean_results_1 _res = {v_b_612_, v_tag_633_};
return _res;
}
v___jp_620_:
{
lean_object* v___y_622_; uint8_t v___y_623_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visit(v___y_621_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
if (v___y_623_ == 0)
{
size_t v___x_624_; size_t v___x_625_; 
v___x_624_ = ((size_t)1ULL);
v___x_625_ = lean_usize_add(v_i_610_, v___x_624_);
v_i_610_ = v___x_625_;
v_b_612_ = v___y_622_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_622_, v___y_623_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visit_spec__0___boxed(lean_object* v_as_634_, lean_object* v_i_635_, lean_object* v_stop_636_, lean_object* v_b_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
size_t v_i_boxed_645_; size_t v_stop_boxed_646_; lean_object* v_res_647_; 
v_i_boxed_645_ = lean_unbox_usize(v_i_635_);
lean_dec(v_i_635_);
v_stop_boxed_646_ = lean_unbox_usize(v_stop_636_);
lean_dec(v_stop_636_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_visit_spec__0(v_as_634_, v_i_boxed_645_, v_stop_boxed_646_, v_b_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
v_res_647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_647_, 0, _res.v0);
}
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
lean_dec(v___y_641_);
lean_dec_ref(v___y_640_);
lean_dec(v___y_639_);
lean_dec_ref(v___y_638_);
lean_dec_ref(v_as_634_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_visit___boxed(lean_object* v_code_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_res_656_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_visit(v_code_648_, v_a_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_);
v_res_656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_656_, 0, _res.v0);
}
lean_dec(v_a_654_);
lean_dec_ref(v_a_653_);
lean_dec(v_a_652_);
lean_dec_ref(v_a_651_);
lean_dec(v_a_650_);
lean_dec_ref(v_a_649_);
return v_res_656_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0___redArg(lean_object* v_f_657_, lean_object* v_v_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_){
_start:
{
if (lean_ptr_tag(v_v_658_) == 0)
{
lean_object* v_code_666_; lean_object* v___x_667_; 
v_code_666_ = lean_ctor_get(v_v_658_, 0);
lean_inc_ref(v_code_666_);
lean_dec_ref_known(v_v_658_, 1);
lean_inc(v___y_664_);
lean_inc_ref(v___y_663_);
lean_inc(v___y_662_);
lean_inc_ref(v___y_661_);
lean_inc(v___y_660_);
lean_inc_ref(v___y_659_);
v___x_667_ = lean_apply_8(v_f_657_, v_code_666_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_667_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_667_);
lean_dec_ref(v___x_667_);
return _res;
}
else
{
lean_object* v___x_668_; uint8_t v_tag_669_; 
lean_dec_ref_known(v_v_658_, 1);
lean_dec_ref(v_f_657_);
v___x_668_ = lean_box(0);
v_tag_669_ = 0;
struct lean_results_1 _res = {v___x_668_, v_tag_669_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0___redArg___boxed(lean_object* v_f_670_, lean_object* v_v_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
lean_object* v_res_679_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0___redArg(v_f_670_, v_v_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
return v_res_679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0(uint8_t v_pu_680_, lean_object* v_f_681_, lean_object* v_v_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0___redArg(v_f_681_, v_v_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0___boxed(lean_object* v_pu_692_, lean_object* v_f_693_, lean_object* v_v_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_){
_start:
{
uint8_t v_pu_boxed_702_; lean_object* v_res_703_; 
v_pu_boxed_702_ = lean_unbox(v_pu_692_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0(v_pu_boxed_702_, v_f_693_, v_v_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_);
v_res_703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_703_, 0, _res.v0);
}
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__1(lean_object* v_as_704_, size_t v_i_705_, size_t v_stop_706_, lean_object* v_b_707_){
_start:
{
uint8_t v___x_708_; 
v___x_708_ = lean_usize_dec_eq(v_i_705_, v_stop_706_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; lean_object* v_fvarId_710_; lean_object* v___x_711_; size_t v___x_712_; size_t v___x_713_; 
v___x_709_ = lean_array_uget_borrowed(v_as_704_, v_i_705_);
v_fvarId_710_ = lean_ctor_get(v___x_709_, 0);
lean_inc(v_fvarId_710_);
v___x_711_ = l_Lean_FVarIdSet_insert(v_b_707_, v_fvarId_710_);
v___x_712_ = ((size_t)1ULL);
v___x_713_ = lean_usize_add(v_i_705_, v___x_712_);
v_i_705_ = v___x_713_;
v_b_707_ = v___x_711_;
goto _start;
}
else
{
return v_b_707_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__1___boxed(lean_object* v_as_715_, lean_object* v_i_716_, lean_object* v_stop_717_, lean_object* v_b_718_){
_start:
{
size_t v_i_boxed_719_; size_t v_stop_boxed_720_; lean_object* v_res_721_; 
v_i_boxed_719_ = lean_unbox_usize(v_i_716_);
lean_dec(v_i_716_);
v_stop_boxed_720_ = lean_unbox_usize(v_stop_717_);
lean_dec(v_stop_717_);
v_res_721_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__1(v_as_715_, v_i_boxed_719_, v_stop_boxed_720_, v_b_718_);
lean_dec_ref(v_as_715_);
return v_res_721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FindUsed_collectUsedParams(lean_object* v_decl_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_){
_start:
{
lean_object* v_toSignature_729_; lean_object* v_value_730_; lean_object* v_params_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___y_735_; lean_object* v___x_744_; lean_object* v___x_745_; uint8_t v___x_746_; 
v_toSignature_729_ = lean_ctor_get(v_decl_723_, 0);
v_value_730_ = lean_ctor_get(v_decl_723_, 1);
lean_inc_ref(v_value_730_);
v_params_731_ = lean_ctor_get(v_toSignature_729_, 3);
v___x_732_ = lean_box(1);
v___x_733_ = l_Lean_instEmptyCollectionFVarIdHashSet;
v___x_744_ = lean_unsigned_to_nat(0u);
v___x_745_ = lean_array_get_size(v_params_731_);
v___x_746_ = lean_nat_dec_lt(v___x_744_, v___x_745_);
if (v___x_746_ == 0)
{
v___y_735_ = v___x_732_;
goto v___jp_734_;
}
else
{
size_t v___x_747_; size_t v___x_748_; lean_object* v___x_749_; 
v___x_747_ = ((size_t)0ULL);
v___x_748_ = lean_usize_of_nat(v___x_745_);
v___x_749_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__1(v_params_731_, v___x_747_, v___x_748_, v___x_732_);
v___y_735_ = v___x_749_;
goto v___jp_734_;
}
v___jp_734_:
{
lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___y_739_; uint8_t v___y_740_; 
v___x_736_ = ((lean_object*)(l_Lean_Compiler_LCNF_FindUsed_collectUsedParams___closed__0));
v___x_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_737_, 0, v_decl_723_);
lean_ctor_set(v___x_737_, 1, v___y_735_);
v___x_738_ = lean_st_mk_ref(v___x_733_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_FindUsed_collectUsedParams_spec__0___redArg(v___x_736_, v_value_730_, v___x_737_, v___x_738_, v_a_724_, v_a_725_, v_a_726_, v_a_727_);
v___y_739_ = _res.v0;
v___y_740_ = _res.v1;
}
lean_dec_ref_known(v___x_737_, 2);
if (v___y_740_ == 0)
{
lean_object* v___x_741_; uint8_t v_tag_742_; 
lean_dec(v___y_739_);
v___x_741_ = lean_st_ref_get(v___x_738_);
lean_dec(v___x_738_);
v_tag_742_ = 0;
struct lean_results_1 _res = {v___x_741_, v_tag_742_};
return _res;
}
else
{
uint8_t v_tag_743_; 
lean_dec(v___x_738_);
v_tag_743_ = 1;
struct lean_results_1 _res = {v___y_739_, v_tag_743_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FindUsed_collectUsedParams___boxed(lean_object* v_decl_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_){
_start:
{
lean_object* v_res_756_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_collectUsedParams(v_decl_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_);
v_res_756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_756_, 0, _res.v0);
}
lean_dec(v_a_754_);
lean_dec_ref(v_a_753_);
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
return v_res_756_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__0___closed__0(void){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = l_Lean_Compiler_LCNF_instInhabitedCode_default__1___redArg();
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__0(lean_object* v_msg_758_){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; 
v___x_759_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__0___closed__0, &l_panic___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__0___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__0___closed__0);
v___x_760_ = lean_panic_fn_borrowed(v___x_759_, v_msg_758_);
return v___x_760_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1___redArg(lean_object* v_args_761_, lean_object* v_upperBound_762_, lean_object* v___x_763_, lean_object* v_a_764_, lean_object* v_b_765_){
_start:
{
lean_object* v_a_768_; uint8_t v___x_776_; 
v___x_776_ = lean_nat_dec_lt(v_a_764_, v_upperBound_762_);
if (v___x_776_ == 0)
{
uint8_t v_tag_777_; 
lean_dec(v_a_764_);
v_tag_777_ = 0;
struct lean_results_1 _res = {v_b_765_, v_tag_777_};
return _res;
}
else
{
lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_778_ = lean_array_get_size(v___x_763_);
v___x_779_ = lean_nat_dec_lt(v_a_764_, v___x_778_);
if (v___x_779_ == 0)
{
goto v___jp_773_;
}
else
{
lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_780_ = lean_array_fget_borrowed(v___x_763_, v_a_764_);
v___x_781_ = lean_unbox(v___x_780_);
if (v___x_781_ == 0)
{
v_a_768_ = v_b_765_;
goto v___jp_767_;
}
else
{
goto v___jp_773_;
}
}
}
v___jp_767_:
{
lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_769_ = lean_unsigned_to_nat(1u);
v___x_770_ = lean_nat_add(v_a_764_, v___x_769_);
lean_dec(v_a_764_);
v_a_764_ = v___x_770_;
v_b_765_ = v_a_768_;
goto _start;
}
v___jp_773_:
{
lean_object* v___x_774_; lean_object* v___x_775_; 
v___x_774_ = lean_array_fget_borrowed(v_args_761_, v_a_764_);
lean_inc(v___x_774_);
v___x_775_ = lean_array_push(v_b_765_, v___x_774_);
v_a_768_ = v___x_775_;
goto v___jp_767_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1___redArg___boxed(lean_object* v_args_782_, lean_object* v_upperBound_783_, lean_object* v___x_784_, lean_object* v_a_785_, lean_object* v_b_786_, lean_object* v___y_787_){
_start:
{
lean_object* v_res_788_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1___redArg(v_args_782_, v_upperBound_783_, v___x_784_, v_a_785_, v_b_786_);
v_res_788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_788_, 0, _res.v0);
}
lean_dec_ref(v___x_784_);
lean_dec(v_upperBound_783_);
lean_dec_ref(v_args_782_);
return v_res_788_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__3(void){
_start:
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_792_ = ((lean_object*)(l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__2));
v___x_793_ = lean_unsigned_to_nat(9u);
v___x_794_ = lean_unsigned_to_nat(675u);
v___x_795_ = ((lean_object*)(l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__1));
v___x_796_ = ((lean_object*)(l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__0));
v___x_797_ = l_mkPanicMessageWithDecl(v___x_796_, v___x_795_, v___x_794_, v___x_793_, v___x_792_);
return v___x_797_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ReduceArity_reduce(lean_object* v_code_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_){
_start:
{
lean_object* v_decl_812_; lean_object* v_k_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; 
switch(lean_ptr_tag(v_code_804_))
{
case 0:
{
lean_object* v_decl_891_; lean_object* v_k_892_; lean_object* v_argsNew_894_; lean_object* v___y_895_; lean_object* v_auxDeclName_896_; lean_object* v___y_897_; lean_object* v___y_898_; lean_object* v___y_899_; lean_object* v___y_900_; lean_object* v_value_936_; 
v_decl_891_ = lean_ctor_get(v_code_804_, 0);
v_k_892_ = lean_ctor_get(v_code_804_, 1);
v_value_936_ = lean_ctor_get(v_decl_891_, 3);
if (lean_obj_tag(v_value_936_) == 3)
{
lean_object* v_declName_937_; lean_object* v_args_938_; lean_object* v_declName_939_; lean_object* v_auxDeclName_940_; lean_object* v_paramMask_941_; uint8_t v_allUnused_942_; uint8_t v___x_943_; 
v_declName_937_ = lean_ctor_get(v_value_936_, 0);
v_args_938_ = lean_ctor_get(v_value_936_, 2);
v_declName_939_ = lean_ctor_get(v_a_805_, 0);
v_auxDeclName_940_ = lean_ctor_get(v_a_805_, 1);
v_paramMask_941_ = lean_ctor_get(v_a_805_, 2);
v_allUnused_942_ = lean_ctor_get_uint8(v_a_805_, sizeof(void*)*3);
v___x_943_ = lean_name_eq(v_declName_937_, v_declName_939_);
if (v___x_943_ == 0)
{
lean_object* v___y_944_; uint8_t v___y_945_; 
lean_inc_ref(v_k_892_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceArity_reduce(v_k_892_, v_a_805_, v_a_806_, v_a_807_, v_a_808_, v_a_809_);
v___y_944_ = _res.v0;
v___y_945_ = _res.v1;
}
if (v___y_945_ == 0)
{
size_t v___x_946_; size_t v___x_947_; uint8_t v___x_948_; 
v___x_946_ = lean_ptr_addr(v_k_892_);
v___x_947_ = lean_ptr_addr(v___y_944_);
v___x_948_ = lean_usize_dec_eq(v___x_946_, v___x_947_);
if (v___x_948_ == 0)
{
lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_956_; 
lean_inc_ref(v_decl_891_);
v_isSharedCheck_956_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_956_ == 0)
{
lean_object* v_unused_957_; lean_object* v_unused_958_; 
v_unused_957_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_957_);
v_unused_958_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_958_);
v___x_950_ = v_code_804_;
v_isShared_951_ = v_isSharedCheck_956_;
goto v_resetjp_949_;
}
else
{
lean_dec(v_code_804_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_956_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_953_; 
if (v_isShared_951_ == 0)
{
lean_ctor_set(v___x_950_, 1, v___y_944_);
v___x_953_ = v___x_950_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v_decl_891_);
lean_ctor_set(v_reuseFailAlloc_955_, 1, v___y_944_);
v___x_953_ = v_reuseFailAlloc_955_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
uint8_t v_tag_954_; 
v_tag_954_ = 0;
struct lean_results_1 _res = {v___x_953_, v_tag_954_};
return _res;
}
}
}
else
{
size_t v___x_959_; size_t v___x_960_; uint8_t v___x_961_; 
v___x_959_ = lean_ptr_addr(v_decl_891_);
v___x_960_ = lean_ptr_addr(v_decl_891_);
v___x_961_ = lean_usize_dec_eq(v___x_959_, v___x_960_);
if (v___x_961_ == 0)
{
lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_969_; 
lean_inc_ref(v_decl_891_);
v_isSharedCheck_969_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_969_ == 0)
{
lean_object* v_unused_970_; lean_object* v_unused_971_; 
v_unused_970_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_970_);
v_unused_971_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_971_);
v___x_963_ = v_code_804_;
v_isShared_964_ = v_isSharedCheck_969_;
goto v_resetjp_962_;
}
else
{
lean_dec(v_code_804_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_969_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_966_; 
if (v_isShared_964_ == 0)
{
lean_ctor_set(v___x_963_, 1, v___y_944_);
v___x_966_ = v___x_963_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_decl_891_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v___y_944_);
v___x_966_ = v_reuseFailAlloc_968_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
uint8_t v_tag_967_; 
v_tag_967_ = 0;
struct lean_results_1 _res = {v___x_966_, v_tag_967_};
return _res;
}
}
}
else
{
uint8_t v_tag_972_; 
lean_dec(v___y_944_);
v_tag_972_ = 0;
struct lean_results_1 _res = {v_code_804_, v_tag_972_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_804_, 2);
struct lean_results_1 _res = {v___y_944_, v___y_945_};
return _res;
}
}
else
{
if (v_allUnused_942_ == 0)
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___y_976_; uint8_t v___y_977_; 
v___x_973_ = lean_array_get_size(v_args_938_);
v___x_974_ = lean_unsigned_to_nat(0u);
v___x_975_ = ((lean_object*)(l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__4));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1___redArg(v_args_938_, v___x_973_, v_paramMask_941_, v___x_974_, v___x_975_);
v___y_976_ = _res.v0;
v___y_977_ = _res.v1;
}
if (v___y_977_ == 0)
{
v_argsNew_894_ = v___y_976_;
v___y_895_ = v_a_805_;
v_auxDeclName_896_ = v_auxDeclName_940_;
v___y_897_ = v_a_806_;
v___y_898_ = v_a_807_;
v___y_899_ = v_a_808_;
v___y_900_ = v_a_809_;
goto v___jp_893_;
}
else
{
uint8_t v_tag_978_; 
lean_dec_ref_known(v_code_804_, 2);
v_tag_978_ = 1;
struct lean_results_1 _res = {v___y_976_, v_tag_978_};
return _res;
}
}
else
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_979_ = ((lean_object*)(l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__5));
v___x_980_ = lean_array_get_size(v_paramMask_941_);
v___x_981_ = lean_array_get_size(v_args_938_);
v___x_982_ = l_Array_extract___redArg(v_args_938_, v___x_980_, v___x_981_);
v___x_983_ = l_Array_append___redArg(v___x_979_, v___x_982_);
lean_dec_ref(v___x_982_);
v_argsNew_894_ = v___x_983_;
v___y_895_ = v_a_805_;
v_auxDeclName_896_ = v_auxDeclName_940_;
v___y_897_ = v_a_806_;
v___y_898_ = v_a_807_;
v___y_899_ = v_a_808_;
v___y_900_ = v_a_809_;
goto v___jp_893_;
}
}
}
else
{
lean_object* v___y_984_; uint8_t v___y_985_; 
lean_inc_ref(v_k_892_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceArity_reduce(v_k_892_, v_a_805_, v_a_806_, v_a_807_, v_a_808_, v_a_809_);
v___y_984_ = _res.v0;
v___y_985_ = _res.v1;
}
if (v___y_985_ == 0)
{
size_t v___x_986_; size_t v___x_987_; uint8_t v___x_988_; 
v___x_986_ = lean_ptr_addr(v_k_892_);
v___x_987_ = lean_ptr_addr(v___y_984_);
v___x_988_ = lean_usize_dec_eq(v___x_986_, v___x_987_);
if (v___x_988_ == 0)
{
lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_996_; 
lean_inc_ref(v_decl_891_);
v_isSharedCheck_996_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_996_ == 0)
{
lean_object* v_unused_997_; lean_object* v_unused_998_; 
v_unused_997_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_997_);
v_unused_998_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_998_);
v___x_990_ = v_code_804_;
v_isShared_991_ = v_isSharedCheck_996_;
goto v_resetjp_989_;
}
else
{
lean_dec(v_code_804_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_996_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_993_; 
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 1, v___y_984_);
v___x_993_ = v___x_990_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_decl_891_);
lean_ctor_set(v_reuseFailAlloc_995_, 1, v___y_984_);
v___x_993_ = v_reuseFailAlloc_995_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
uint8_t v_tag_994_; 
v_tag_994_ = 0;
struct lean_results_1 _res = {v___x_993_, v_tag_994_};
return _res;
}
}
}
else
{
size_t v___x_999_; size_t v___x_1000_; uint8_t v___x_1001_; 
v___x_999_ = lean_ptr_addr(v_decl_891_);
v___x_1000_ = lean_ptr_addr(v_decl_891_);
v___x_1001_ = lean_usize_dec_eq(v___x_999_, v___x_1000_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1003_; uint8_t v_isShared_1004_; uint8_t v_isSharedCheck_1009_; 
lean_inc_ref(v_decl_891_);
v_isSharedCheck_1009_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_1009_ == 0)
{
lean_object* v_unused_1010_; lean_object* v_unused_1011_; 
v_unused_1010_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_1010_);
v_unused_1011_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_1011_);
v___x_1003_ = v_code_804_;
v_isShared_1004_ = v_isSharedCheck_1009_;
goto v_resetjp_1002_;
}
else
{
lean_dec(v_code_804_);
v___x_1003_ = lean_box(0);
v_isShared_1004_ = v_isSharedCheck_1009_;
goto v_resetjp_1002_;
}
v_resetjp_1002_:
{
lean_object* v___x_1006_; 
if (v_isShared_1004_ == 0)
{
lean_ctor_set(v___x_1003_, 1, v___y_984_);
v___x_1006_ = v___x_1003_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v_decl_891_);
lean_ctor_set(v_reuseFailAlloc_1008_, 1, v___y_984_);
v___x_1006_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
uint8_t v_tag_1007_; 
v_tag_1007_ = 0;
struct lean_results_1 _res = {v___x_1006_, v_tag_1007_};
return _res;
}
}
}
else
{
uint8_t v_tag_1012_; 
lean_dec(v___y_984_);
v_tag_1012_ = 0;
struct lean_results_1 _res = {v_code_804_, v_tag_1012_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_804_, 2);
struct lean_results_1 _res = {v___y_984_, v___y_985_};
return _res;
}
}
v___jp_893_:
{
uint8_t v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___y_904_; uint8_t v___y_905_; 
v___x_901_ = 0;
v___x_902_ = lean_box(0);
lean_inc(v_auxDeclName_896_);
v___x_903_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_903_, 0, v_auxDeclName_896_);
lean_ctor_set(v___x_903_, 1, v___x_902_);
lean_ctor_set(v___x_903_, 2, v_argsNew_894_);
lean_inc_ref(v_decl_891_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_updateValue___redArg(v___x_901_, v_decl_891_, v___x_903_, v___y_898_);
v___y_904_ = _res.v0;
v___y_905_ = _res.v1;
}
if (v___y_905_ == 0)
{
lean_object* v___y_906_; uint8_t v___y_907_; 
lean_inc_ref(v_k_892_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceArity_reduce(v_k_892_, v___y_895_, v___y_897_, v___y_898_, v___y_899_, v___y_900_);
v___y_906_ = _res.v0;
v___y_907_ = _res.v1;
}
if (v___y_907_ == 0)
{
size_t v___x_908_; size_t v___x_909_; uint8_t v___x_910_; 
v___x_908_ = lean_ptr_addr(v_k_892_);
v___x_909_ = lean_ptr_addr(v___y_906_);
v___x_910_ = lean_usize_dec_eq(v___x_908_, v___x_909_);
if (v___x_910_ == 0)
{
lean_object* v___x_912_; uint8_t v_isShared_913_; uint8_t v_isSharedCheck_918_; 
v_isSharedCheck_918_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_918_ == 0)
{
lean_object* v_unused_919_; lean_object* v_unused_920_; 
v_unused_919_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_919_);
v_unused_920_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_920_);
v___x_912_ = v_code_804_;
v_isShared_913_ = v_isSharedCheck_918_;
goto v_resetjp_911_;
}
else
{
lean_dec(v_code_804_);
v___x_912_ = lean_box(0);
v_isShared_913_ = v_isSharedCheck_918_;
goto v_resetjp_911_;
}
v_resetjp_911_:
{
lean_object* v___x_915_; 
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 1, v___y_906_);
lean_ctor_set(v___x_912_, 0, v___y_904_);
v___x_915_ = v___x_912_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v___y_904_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v___y_906_);
v___x_915_ = v_reuseFailAlloc_917_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
uint8_t v_tag_916_; 
v_tag_916_ = 0;
struct lean_results_1 _res = {v___x_915_, v_tag_916_};
return _res;
}
}
}
else
{
size_t v___x_921_; size_t v___x_922_; uint8_t v___x_923_; 
v___x_921_ = lean_ptr_addr(v_decl_891_);
v___x_922_ = lean_ptr_addr(v___y_904_);
v___x_923_ = lean_usize_dec_eq(v___x_921_, v___x_922_);
if (v___x_923_ == 0)
{
lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_931_; 
v_isSharedCheck_931_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_931_ == 0)
{
lean_object* v_unused_932_; lean_object* v_unused_933_; 
v_unused_932_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_932_);
v_unused_933_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_933_);
v___x_925_ = v_code_804_;
v_isShared_926_ = v_isSharedCheck_931_;
goto v_resetjp_924_;
}
else
{
lean_dec(v_code_804_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_931_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_928_; 
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 1, v___y_906_);
lean_ctor_set(v___x_925_, 0, v___y_904_);
v___x_928_ = v___x_925_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___y_904_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v___y_906_);
v___x_928_ = v_reuseFailAlloc_930_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
uint8_t v_tag_929_; 
v_tag_929_ = 0;
struct lean_results_1 _res = {v___x_928_, v_tag_929_};
return _res;
}
}
}
else
{
uint8_t v_tag_934_; 
lean_dec(v___y_906_);
lean_dec(v___y_904_);
v_tag_934_ = 0;
struct lean_results_1 _res = {v_code_804_, v_tag_934_};
return _res;
}
}
}
else
{
lean_dec(v___y_904_);
lean_dec_ref_known(v_code_804_, 2);
struct lean_results_1 _res = {v___y_906_, v___y_907_};
return _res;
}
}
else
{
uint8_t v_tag_935_; 
lean_dec_ref_known(v_code_804_, 2);
v_tag_935_ = 1;
struct lean_results_1 _res = {v___y_904_, v_tag_935_};
return _res;
}
}
}
case 1:
{
lean_object* v_decl_1013_; lean_object* v_k_1014_; 
v_decl_1013_ = lean_ctor_get(v_code_804_, 0);
v_k_1014_ = lean_ctor_get(v_code_804_, 1);
lean_inc_ref(v_k_1014_);
lean_inc_ref(v_decl_1013_);
v_decl_812_ = v_decl_1013_;
v_k_813_ = v_k_1014_;
v___y_814_ = v_a_805_;
v___y_815_ = v_a_806_;
v___y_816_ = v_a_807_;
v___y_817_ = v_a_808_;
v___y_818_ = v_a_809_;
goto v___jp_811_;
}
case 2:
{
lean_object* v_decl_1015_; lean_object* v_k_1016_; 
v_decl_1015_ = lean_ctor_get(v_code_804_, 0);
v_k_1016_ = lean_ctor_get(v_code_804_, 1);
lean_inc_ref(v_k_1016_);
lean_inc_ref(v_decl_1015_);
v_decl_812_ = v_decl_1015_;
v_k_813_ = v_k_1016_;
v___y_814_ = v_a_805_;
v___y_815_ = v_a_806_;
v___y_816_ = v_a_807_;
v___y_817_ = v_a_808_;
v___y_818_ = v_a_809_;
goto v___jp_811_;
}
case 4:
{
lean_object* v_cases_1017_; lean_object* v_typeName_1018_; lean_object* v_resultType_1019_; lean_object* v_discr_1020_; lean_object* v_alts_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1045_; 
v_cases_1017_ = lean_ctor_get(v_code_804_, 0);
lean_inc_ref(v_cases_1017_);
v_typeName_1018_ = lean_ctor_get(v_cases_1017_, 0);
v_resultType_1019_ = lean_ctor_get(v_cases_1017_, 1);
v_discr_1020_ = lean_ctor_get(v_cases_1017_, 2);
v_alts_1021_ = lean_ctor_get(v_cases_1017_, 3);
v_isSharedCheck_1045_ = !lean_is_exclusive(v_cases_1017_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1023_ = v_cases_1017_;
v_isShared_1024_ = v_isSharedCheck_1045_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_alts_1021_);
lean_inc(v_discr_1020_);
lean_inc(v_resultType_1019_);
lean_inc(v_typeName_1018_);
lean_dec(v_cases_1017_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1045_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1025_; lean_object* v___y_1026_; uint8_t v___y_1027_; 
v___x_1025_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1021_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__2(v___x_1025_, v_alts_1021_, v_a_805_, v_a_806_, v_a_807_, v_a_808_, v_a_809_);
v___y_1026_ = _res.v0;
v___y_1027_ = _res.v1;
}
if (v___y_1027_ == 0)
{
size_t v___x_1028_; size_t v___x_1029_; uint8_t v___x_1030_; 
v___x_1028_ = lean_ptr_addr(v_alts_1021_);
lean_dec_ref(v_alts_1021_);
v___x_1029_ = lean_ptr_addr(v___y_1026_);
v___x_1030_ = lean_usize_dec_eq(v___x_1028_, v___x_1029_);
if (v___x_1030_ == 0)
{
lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1041_; 
v_isSharedCheck_1041_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_1041_ == 0)
{
lean_object* v_unused_1042_; 
v_unused_1042_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_1042_);
v___x_1032_ = v_code_804_;
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
else
{
lean_dec(v_code_804_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v___x_1035_; 
if (v_isShared_1024_ == 0)
{
lean_ctor_set(v___x_1023_, 3, v___y_1026_);
v___x_1035_ = v___x_1023_;
goto v_reusejp_1034_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_typeName_1018_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_resultType_1019_);
lean_ctor_set(v_reuseFailAlloc_1040_, 2, v_discr_1020_);
lean_ctor_set(v_reuseFailAlloc_1040_, 3, v___y_1026_);
v___x_1035_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1034_;
}
v_reusejp_1034_:
{
lean_object* v___x_1037_; 
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 0, v___x_1035_);
v___x_1037_ = v___x_1032_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1035_);
v___x_1037_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
uint8_t v_tag_1038_; 
v_tag_1038_ = 0;
struct lean_results_1 _res = {v___x_1037_, v_tag_1038_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1043_; 
lean_dec(v___y_1026_);
lean_del_object(v___x_1023_);
lean_dec(v_discr_1020_);
lean_dec_ref(v_resultType_1019_);
lean_dec(v_typeName_1018_);
v_tag_1043_ = 0;
struct lean_results_1 _res = {v_code_804_, v_tag_1043_};
return _res;
}
}
else
{
uint8_t v_tag_1044_; 
lean_del_object(v___x_1023_);
lean_dec_ref(v_alts_1021_);
lean_dec(v_discr_1020_);
lean_dec_ref(v_resultType_1019_);
lean_dec(v_typeName_1018_);
lean_dec_ref_known(v_code_804_, 1);
v_tag_1044_ = 1;
struct lean_results_1 _res = {v___y_1026_, v_tag_1044_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_1046_; 
v_tag_1046_ = 0;
struct lean_results_1 _res = {v_code_804_, v_tag_1046_};
return _res;
}
}
v___jp_811_:
{
lean_object* v_params_819_; lean_object* v_type_820_; lean_object* v_value_821_; uint8_t v___x_822_; lean_object* v___y_823_; uint8_t v___y_824_; 
v_params_819_ = lean_ctor_get(v_decl_812_, 2);
lean_inc_ref(v_params_819_);
v_type_820_ = lean_ctor_get(v_decl_812_, 3);
lean_inc_ref(v_type_820_);
v_value_821_ = lean_ctor_get(v_decl_812_, 4);
v___x_822_ = 0;
lean_inc_ref(v_value_821_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceArity_reduce(v_value_821_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v___y_823_ = _res.v0;
v___y_824_ = _res.v1;
}
if (v___y_824_ == 0)
{
lean_object* v___y_825_; uint8_t v___y_826_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_822_, v_decl_812_, v_type_820_, v_params_819_, v___y_823_, v___y_816_);
v___y_825_ = _res.v0;
v___y_826_ = _res.v1;
}
if (v___y_826_ == 0)
{
lean_object* v___y_827_; uint8_t v___y_828_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceArity_reduce(v_k_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v___y_827_ = _res.v0;
v___y_828_ = _res.v1;
}
if (v___y_828_ == 0)
{
switch(lean_ptr_tag(v_code_804_))
{
case 1:
{
lean_object* v_decl_829_; lean_object* v_k_830_; size_t v___x_831_; size_t v___x_832_; uint8_t v___x_833_; 
v_decl_829_ = lean_ctor_get(v_code_804_, 0);
v_k_830_ = lean_ctor_get(v_code_804_, 1);
v___x_831_ = lean_ptr_addr(v_k_830_);
v___x_832_ = lean_ptr_addr(v___y_827_);
v___x_833_ = lean_usize_dec_eq(v___x_831_, v___x_832_);
if (v___x_833_ == 0)
{
lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_841_; 
v_isSharedCheck_841_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_841_ == 0)
{
lean_object* v_unused_842_; lean_object* v_unused_843_; 
v_unused_842_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_842_);
v_unused_843_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_843_);
v___x_835_ = v_code_804_;
v_isShared_836_ = v_isSharedCheck_841_;
goto v_resetjp_834_;
}
else
{
lean_dec(v_code_804_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_841_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
lean_object* v___x_838_; 
if (v_isShared_836_ == 0)
{
lean_ctor_set(v___x_835_, 1, v___y_827_);
lean_ctor_set(v___x_835_, 0, v___y_825_);
v___x_838_ = v___x_835_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v___y_825_);
lean_ctor_set(v_reuseFailAlloc_840_, 1, v___y_827_);
v___x_838_ = v_reuseFailAlloc_840_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
uint8_t v_tag_839_; 
v_tag_839_ = 0;
struct lean_results_1 _res = {v___x_838_, v_tag_839_};
return _res;
}
}
}
else
{
size_t v___x_844_; size_t v___x_845_; uint8_t v___x_846_; 
v___x_844_ = lean_ptr_addr(v_decl_829_);
v___x_845_ = lean_ptr_addr(v___y_825_);
v___x_846_ = lean_usize_dec_eq(v___x_844_, v___x_845_);
if (v___x_846_ == 0)
{
lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_854_; 
v_isSharedCheck_854_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_854_ == 0)
{
lean_object* v_unused_855_; lean_object* v_unused_856_; 
v_unused_855_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_855_);
v_unused_856_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_856_);
v___x_848_ = v_code_804_;
v_isShared_849_ = v_isSharedCheck_854_;
goto v_resetjp_847_;
}
else
{
lean_dec(v_code_804_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_854_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
lean_object* v___x_851_; 
if (v_isShared_849_ == 0)
{
lean_ctor_set(v___x_848_, 1, v___y_827_);
lean_ctor_set(v___x_848_, 0, v___y_825_);
v___x_851_ = v___x_848_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___y_825_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v___y_827_);
v___x_851_ = v_reuseFailAlloc_853_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
uint8_t v_tag_852_; 
v_tag_852_ = 0;
struct lean_results_1 _res = {v___x_851_, v_tag_852_};
return _res;
}
}
}
else
{
uint8_t v_tag_857_; 
lean_dec(v___y_827_);
lean_dec(v___y_825_);
v_tag_857_ = 0;
struct lean_results_1 _res = {v_code_804_, v_tag_857_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_858_; lean_object* v_k_859_; size_t v___x_860_; size_t v___x_861_; uint8_t v___x_862_; 
v_decl_858_ = lean_ctor_get(v_code_804_, 0);
v_k_859_ = lean_ctor_get(v_code_804_, 1);
v___x_860_ = lean_ptr_addr(v_k_859_);
v___x_861_ = lean_ptr_addr(v___y_827_);
v___x_862_ = lean_usize_dec_eq(v___x_860_, v___x_861_);
if (v___x_862_ == 0)
{
lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_870_; 
v_isSharedCheck_870_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_870_ == 0)
{
lean_object* v_unused_871_; lean_object* v_unused_872_; 
v_unused_871_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_871_);
v_unused_872_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_872_);
v___x_864_ = v_code_804_;
v_isShared_865_ = v_isSharedCheck_870_;
goto v_resetjp_863_;
}
else
{
lean_dec(v_code_804_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_870_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v___x_867_; 
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 1, v___y_827_);
lean_ctor_set(v___x_864_, 0, v___y_825_);
v___x_867_ = v___x_864_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v___y_825_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v___y_827_);
v___x_867_ = v_reuseFailAlloc_869_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
uint8_t v_tag_868_; 
v_tag_868_ = 0;
struct lean_results_1 _res = {v___x_867_, v_tag_868_};
return _res;
}
}
}
else
{
size_t v___x_873_; size_t v___x_874_; uint8_t v___x_875_; 
v___x_873_ = lean_ptr_addr(v_decl_858_);
v___x_874_ = lean_ptr_addr(v___y_825_);
v___x_875_ = lean_usize_dec_eq(v___x_873_, v___x_874_);
if (v___x_875_ == 0)
{
lean_object* v___x_877_; uint8_t v_isShared_878_; uint8_t v_isSharedCheck_883_; 
v_isSharedCheck_883_ = !lean_is_exclusive(v_code_804_);
if (v_isSharedCheck_883_ == 0)
{
lean_object* v_unused_884_; lean_object* v_unused_885_; 
v_unused_884_ = lean_ctor_get(v_code_804_, 1);
lean_dec(v_unused_884_);
v_unused_885_ = lean_ctor_get(v_code_804_, 0);
lean_dec(v_unused_885_);
v___x_877_ = v_code_804_;
v_isShared_878_ = v_isSharedCheck_883_;
goto v_resetjp_876_;
}
else
{
lean_dec(v_code_804_);
v___x_877_ = lean_box(0);
v_isShared_878_ = v_isSharedCheck_883_;
goto v_resetjp_876_;
}
v_resetjp_876_:
{
lean_object* v___x_880_; 
if (v_isShared_878_ == 0)
{
lean_ctor_set(v___x_877_, 1, v___y_827_);
lean_ctor_set(v___x_877_, 0, v___y_825_);
v___x_880_ = v___x_877_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___y_825_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v___y_827_);
v___x_880_ = v_reuseFailAlloc_882_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
uint8_t v_tag_881_; 
v_tag_881_ = 0;
struct lean_results_1 _res = {v___x_880_, v_tag_881_};
return _res;
}
}
}
else
{
uint8_t v_tag_886_; 
lean_dec(v___y_827_);
lean_dec(v___y_825_);
v_tag_886_ = 0;
struct lean_results_1 _res = {v_code_804_, v_tag_886_};
return _res;
}
}
}
default: 
{
lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v_tag_889_; 
lean_dec(v___y_827_);
lean_dec(v___y_825_);
lean_dec_ref(v_code_804_);
v___x_887_ = lean_obj_once(&l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__3, &l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__3_once, _init_l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__3);
v___x_888_ = l_panic___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__0(v___x_887_);
v_tag_889_ = 0;
struct lean_results_1 _res = {v___x_888_, v_tag_889_};
return _res;
}
}
}
else
{
lean_dec(v___y_825_);
lean_dec_ref(v_code_804_);
struct lean_results_1 _res = {v___y_827_, v___y_828_};
return _res;
}
}
else
{
uint8_t v_tag_890_; 
lean_dec_ref(v_k_813_);
lean_dec_ref(v_code_804_);
v_tag_890_ = 1;
struct lean_results_1 _res = {v___y_825_, v_tag_890_};
return _res;
}
}
else
{
lean_dec_ref(v_type_820_);
lean_dec_ref(v_params_819_);
lean_dec_ref(v_k_813_);
lean_dec_ref(v_decl_812_);
lean_dec_ref(v_code_804_);
struct lean_results_1 _res = {v___y_823_, v___y_824_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__2(lean_object* v_i_1047_, lean_object* v_as_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v___x_1055_; uint8_t v___x_1056_; 
v___x_1055_ = lean_array_get_size(v_as_1048_);
v___x_1056_ = lean_nat_dec_lt(v_i_1047_, v___x_1055_);
if (v___x_1056_ == 0)
{
uint8_t v_tag_1057_; 
lean_dec(v_i_1047_);
v_tag_1057_ = 0;
struct lean_results_1 _res = {v_as_1048_, v_tag_1057_};
return _res;
}
else
{
lean_object* v_a_1058_; lean_object* v___y_1060_; 
v_a_1058_ = lean_array_fget_borrowed(v_as_1048_, v_i_1047_);
switch(lean_obj_tag(v_a_1058_))
{
case 0:
{
lean_object* v_code_1077_; 
v_code_1077_ = lean_ctor_get(v_a_1058_, 2);
lean_inc_ref(v_code_1077_);
v___y_1060_ = v_code_1077_;
goto v___jp_1059_;
}
case 1:
{
lean_object* v_code_1078_; 
v_code_1078_ = lean_ctor_get(v_a_1058_, 1);
lean_inc_ref(v_code_1078_);
v___y_1060_ = v_code_1078_;
goto v___jp_1059_;
}
case 2:
{
lean_object* v_code_1079_; 
v_code_1079_ = lean_ctor_get(v_a_1058_, 0);
lean_inc_ref(v_code_1079_);
v___y_1060_ = v_code_1079_;
goto v___jp_1059_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1059_:
{
lean_object* v___y_1061_; uint8_t v___y_1062_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceArity_reduce(v___y_1060_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_);
v___y_1061_ = _res.v0;
v___y_1062_ = _res.v1;
}
if (v___y_1062_ == 0)
{
lean_object* v___x_1063_; size_t v___x_1064_; size_t v___x_1065_; uint8_t v___x_1066_; 
lean_inc(v_a_1058_);
v___x_1063_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1058_, v___y_1061_);
v___x_1064_ = lean_ptr_addr(v_a_1058_);
v___x_1065_ = lean_ptr_addr(v___x_1063_);
v___x_1066_ = lean_usize_dec_eq(v___x_1064_, v___x_1065_);
if (v___x_1066_ == 0)
{
lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1067_ = lean_unsigned_to_nat(1u);
v___x_1068_ = lean_nat_add(v_i_1047_, v___x_1067_);
v___x_1069_ = lean_array_fset(v_as_1048_, v_i_1047_, v___x_1063_);
lean_dec(v_i_1047_);
v_i_1047_ = v___x_1068_;
v_as_1048_ = v___x_1069_;
goto _start;
}
else
{
lean_object* v___x_1072_; lean_object* v___x_1073_; 
lean_dec_ref(v___x_1063_);
v___x_1072_ = lean_unsigned_to_nat(1u);
v___x_1073_ = lean_nat_add(v_i_1047_, v___x_1072_);
lean_dec(v_i_1047_);
v_i_1047_ = v___x_1073_;
goto _start;
}
}
else
{
uint8_t v_tag_1076_; 
lean_dec_ref(v_as_1048_);
lean_dec(v_i_1047_);
v_tag_1076_ = 1;
struct lean_results_1 _res = {v___y_1061_, v_tag_1076_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__2___boxed(lean_object* v_i_1080_, lean_object* v_as_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
lean_object* v_res_1088_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__2(v_i_1080_, v_as_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec_ref(v___y_1082_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ReduceArity_reduce___boxed(lean_object* v_code_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_){
_start:
{
lean_object* v_res_1096_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ReduceArity_reduce(v_code_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_);
v_res_1096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1096_, 0, _res.v0);
}
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
lean_dec(v_a_1092_);
lean_dec_ref(v_a_1091_);
lean_dec_ref(v_a_1090_);
return v_res_1096_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1(lean_object* v_args_1097_, lean_object* v_upperBound_1098_, lean_object* v___x_1099_, lean_object* v_inst_1100_, lean_object* v_R_1101_, lean_object* v_a_1102_, lean_object* v_b_1103_, lean_object* v_c_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1___redArg(v_args_1097_, v_upperBound_1098_, v___x_1099_, v_a_1102_, v_b_1103_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1___boxed(lean_object* v_args_1113_, lean_object* v_upperBound_1114_, lean_object* v___x_1115_, lean_object* v_inst_1116_, lean_object* v_R_1117_, lean_object* v_a_1118_, lean_object* v_b_1119_, lean_object* v_c_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v_res_1127_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_ReduceArity_reduce_spec__1(v_args_1113_, v_upperBound_1114_, v___x_1115_, v_inst_1116_, v_R_1117_, v_a_1118_, v_b_1119_, v_c_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec_ref(v___x_1115_);
lean_dec(v_upperBound_1114_);
lean_dec_ref(v_args_1113_);
return v_res_1127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2___redArg(lean_object* v_f_1128_, lean_object* v_v_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
if (lean_ptr_tag(v_v_1129_) == 0)
{
lean_object* v_code_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1148_; 
v_code_1136_ = lean_ctor_get(v_v_1129_, 0);
v_isSharedCheck_1148_ = !lean_is_exclusive(v_v_1129_);
if (v_isSharedCheck_1148_ == 0)
{
v___x_1138_ = v_v_1129_;
v_isShared_1139_ = v_isSharedCheck_1148_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_code_1136_);
lean_dec(v_v_1129_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1148_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v___x_1140_; 
lean_inc(v___y_1134_);
lean_inc_ref(v___y_1133_);
lean_inc(v___y_1132_);
lean_inc_ref(v___y_1131_);
lean_inc_ref(v___y_1130_);
v___x_1140_ = lean_apply_7(v_f_1128_, v_code_1136_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_, lean_box(0));
if (lean_ptr_tag(v___x_1140_) == 0)
{
lean_object* v_a_1141_; lean_object* v___x_1143_; 
v_a_1141_ = lean_ctor_get(v___x_1140_, 0);
lean_inc(v_a_1141_);
lean_dec_ref_known(v___x_1140_, 1);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 0, v_a_1141_);
v___x_1143_ = v___x_1138_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v_a_1141_);
v___x_1143_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
uint8_t v_tag_1144_; 
v_tag_1144_ = 0;
struct lean_results_1 _res = {v___x_1143_, v_tag_1144_};
return _res;
}
}
else
{
lean_object* v_a_1146_; uint8_t v_tag_1147_; 
lean_del_object(v___x_1138_);
v_a_1146_ = lean_ctor_get(v___x_1140_, 0);
lean_inc(v_a_1146_);
lean_dec_ref_known(v___x_1140_, 1);
v_tag_1147_ = 1;
struct lean_results_1 _res = {v_a_1146_, v_tag_1147_};
return _res;
}
}
}
else
{
uint8_t v_tag_1149_; 
lean_dec_ref(v_f_1128_);
v_tag_1149_ = 0;
struct lean_results_1 _res = {v_v_1129_, v_tag_1149_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2___redArg___boxed(lean_object* v_f_1150_, lean_object* v_v_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v_res_1158_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2___redArg(v_f_1150_, v_v_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_);
v_res_1158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1158_, 0, _res.v0);
}
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec_ref(v___y_1152_);
return v_res_1158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2(uint8_t v_pu_1159_, lean_object* v_f_1160_, lean_object* v_v_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2___redArg(v_f_1160_, v_v_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2___boxed(lean_object* v_pu_1170_, lean_object* v_f_1171_, lean_object* v_v_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
uint8_t v_pu_boxed_1179_; lean_object* v_res_1180_; 
v_pu_boxed_1179_ = lean_unbox(v_pu_1170_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2(v_pu_boxed_1179_, v_f_1171_, v_v_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_);
v_res_1180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1180_, 0, _res.v0);
}
lean_dec(v___y_1177_);
lean_dec_ref(v___y_1176_);
lean_dec(v___y_1175_);
lean_dec_ref(v___y_1174_);
lean_dec_ref(v___y_1173_);
return v_res_1180_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__0(void){
_start:
{
lean_object* v___x_1181_; 
v___x_1181_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1181_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__1(void){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__0, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__0);
v___x_1183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
return v___x_1183_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__2(void){
_start:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1184_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__1, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__1_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__1);
v___x_1185_ = lean_unsigned_to_nat(0u);
v___x_1186_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1185_);
lean_ctor_set(v___x_1186_, 1, v___x_1185_);
lean_ctor_set(v___x_1186_, 2, v___x_1185_);
lean_ctor_set(v___x_1186_, 3, v___x_1185_);
lean_ctor_set(v___x_1186_, 4, v___x_1184_);
lean_ctor_set(v___x_1186_, 5, v___x_1184_);
lean_ctor_set(v___x_1186_, 6, v___x_1184_);
lean_ctor_set(v___x_1186_, 7, v___x_1184_);
lean_ctor_set(v___x_1186_, 8, v___x_1184_);
lean_ctor_set(v___x_1186_, 9, v___x_1184_);
lean_ctor_set(v___x_1186_, 10, v___x_1184_);
return v___x_1186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9(lean_object* v_cls_1190_, lean_object* v_msg_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
lean_object* v_ref_1197_; lean_object* v___x_1198_; lean_object* v_env_1199_; lean_object* v___x_1200_; lean_object* v___y_1201_; uint8_t v___y_1202_; 
v_ref_1197_ = lean_ctor_get(v___y_1194_, 2);
v___x_1198_ = lean_st_ref_get(v___y_1195_);
v_env_1199_ = lean_ctor_get(v___x_1198_, 0);
lean_inc_ref(v_env_1199_);
lean_dec(v___x_1198_);
v___x_1200_ = lean_st_ref_get(v___y_1193_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_1192_);
v___y_1201_ = _res.v0;
v___y_1202_ = _res.v1;
}
if (v___y_1202_ == 0)
{
lean_object* v_lctx_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1254_; 
v_lctx_1203_ = lean_ctor_get(v___x_1200_, 0);
v_isSharedCheck_1254_ = !lean_is_exclusive(v___x_1200_);
if (v_isSharedCheck_1254_ == 0)
{
lean_object* v_unused_1255_; 
v_unused_1255_ = lean_ctor_get(v___x_1200_, 1);
lean_dec(v_unused_1255_);
v___x_1205_ = v___x_1200_;
v_isShared_1206_ = v_isSharedCheck_1254_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_lctx_1203_);
lean_dec(v___x_1200_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1254_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
uint8_t v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1213_; 
v___x_1207_ = lean_unbox(v___y_1201_);
lean_dec(v___y_1201_);
v___x_1208_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_1203_, v___x_1207_);
lean_dec_ref(v_lctx_1203_);
v___x_1209_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1194_);
v___x_1210_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__2, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__2_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__2);
v___x_1211_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1211_, 0, v_env_1199_);
lean_ctor_set(v___x_1211_, 1, v___x_1210_);
lean_ctor_set(v___x_1211_, 2, v___x_1208_);
lean_ctor_set(v___x_1211_, 3, v___x_1209_);
if (v_isShared_1206_ == 0)
{
lean_ctor_set_tag(v___x_1205_, 4);
lean_ctor_set(v___x_1205_, 1, v_msg_1191_);
lean_ctor_set(v___x_1205_, 0, v___x_1211_);
v___x_1213_ = v___x_1205_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v___x_1211_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v_msg_1191_);
v___x_1213_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
lean_object* v___x_1214_; lean_object* v_traceState_1215_; lean_object* v_env_1216_; lean_object* v_nextMacroScope_1217_; lean_object* v_ngen_1218_; lean_object* v_auxDeclNGen_1219_; lean_object* v_cache_1220_; lean_object* v_recordedDeps_1221_; lean_object* v_messages_1222_; lean_object* v_infoState_1223_; lean_object* v_snapshotTasks_1224_; lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1252_; 
v___x_1214_ = lean_st_ref_take(v___y_1195_);
v_traceState_1215_ = lean_ctor_get(v___x_1214_, 4);
v_env_1216_ = lean_ctor_get(v___x_1214_, 0);
v_nextMacroScope_1217_ = lean_ctor_get(v___x_1214_, 1);
v_ngen_1218_ = lean_ctor_get(v___x_1214_, 2);
v_auxDeclNGen_1219_ = lean_ctor_get(v___x_1214_, 3);
v_cache_1220_ = lean_ctor_get(v___x_1214_, 5);
v_recordedDeps_1221_ = lean_ctor_get(v___x_1214_, 6);
v_messages_1222_ = lean_ctor_get(v___x_1214_, 7);
v_infoState_1223_ = lean_ctor_get(v___x_1214_, 8);
v_snapshotTasks_1224_ = lean_ctor_get(v___x_1214_, 9);
v_isSharedCheck_1252_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1252_ == 0)
{
v___x_1226_ = v___x_1214_;
v_isShared_1227_ = v_isSharedCheck_1252_;
goto v_resetjp_1225_;
}
else
{
lean_inc(v_snapshotTasks_1224_);
lean_inc(v_infoState_1223_);
lean_inc(v_messages_1222_);
lean_inc(v_recordedDeps_1221_);
lean_inc(v_cache_1220_);
lean_inc(v_traceState_1215_);
lean_inc(v_auxDeclNGen_1219_);
lean_inc(v_ngen_1218_);
lean_inc(v_nextMacroScope_1217_);
lean_inc(v_env_1216_);
lean_dec(v___x_1214_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1252_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
uint64_t v_tid_1228_; lean_object* v_traces_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1251_; 
v_tid_1228_ = lean_ctor_get_uint64(v_traceState_1215_, sizeof(void*)*1);
v_traces_1229_ = lean_ctor_get(v_traceState_1215_, 0);
v_isSharedCheck_1251_ = !lean_is_exclusive(v_traceState_1215_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1231_ = v_traceState_1215_;
v_isShared_1232_ = v_isSharedCheck_1251_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_traces_1229_);
lean_dec(v_traceState_1215_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1251_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; double v___x_1235_; uint8_t v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1244_; 
v___x_1233_ = lean_box(0);
v___x_1234_ = lean_box(0);
v___x_1235_ = lean_float_of_bits(0ULL);
v___x_1236_ = 0;
v___x_1237_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__3));
v___x_1238_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1238_, 0, v_cls_1190_);
lean_ctor_set(v___x_1238_, 1, v___x_1234_);
lean_ctor_set(v___x_1238_, 2, v___x_1237_);
lean_ctor_set_float(v___x_1238_, sizeof(void*)*3, v___x_1235_);
lean_ctor_set_float(v___x_1238_, sizeof(void*)*3 + 8, v___x_1235_);
lean_ctor_set_uint8(v___x_1238_, sizeof(void*)*3 + 16, v___x_1236_);
v___x_1239_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___closed__4));
v___x_1240_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1238_);
lean_ctor_set(v___x_1240_, 1, v___x_1213_);
lean_ctor_set(v___x_1240_, 2, v___x_1239_);
lean_inc(v_ref_1197_);
v___x_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1241_, 0, v_ref_1197_);
lean_ctor_set(v___x_1241_, 1, v___x_1240_);
v___x_1242_ = l_Lean_PersistentArray_push___redArg(v_traces_1229_, v___x_1241_);
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 0, v___x_1242_);
v___x_1244_ = v___x_1231_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v___x_1242_);
lean_ctor_set_uint64(v_reuseFailAlloc_1250_, sizeof(void*)*1, v_tid_1228_);
v___x_1244_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
lean_object* v___x_1246_; 
if (v_isShared_1227_ == 0)
{
lean_ctor_set(v___x_1226_, 4, v___x_1244_);
v___x_1246_ = v___x_1226_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_env_1216_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_nextMacroScope_1217_);
lean_ctor_set(v_reuseFailAlloc_1249_, 2, v_ngen_1218_);
lean_ctor_set(v_reuseFailAlloc_1249_, 3, v_auxDeclNGen_1219_);
lean_ctor_set(v_reuseFailAlloc_1249_, 4, v___x_1244_);
lean_ctor_set(v_reuseFailAlloc_1249_, 5, v_cache_1220_);
lean_ctor_set(v_reuseFailAlloc_1249_, 6, v_recordedDeps_1221_);
lean_ctor_set(v_reuseFailAlloc_1249_, 7, v_messages_1222_);
lean_ctor_set(v_reuseFailAlloc_1249_, 8, v_infoState_1223_);
lean_ctor_set(v_reuseFailAlloc_1249_, 9, v_snapshotTasks_1224_);
v___x_1246_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
lean_object* v___x_1247_; uint8_t v_tag_1248_; 
v___x_1247_ = lean_st_ref_put(v___y_1195_, v___x_1246_);
v_tag_1248_ = 0;
struct lean_results_1 _res = {v___x_1233_, v_tag_1248_};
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
uint8_t v_tag_1256_; 
lean_dec(v___x_1200_);
lean_dec_ref(v_env_1199_);
lean_dec_ref(v_msg_1191_);
lean_dec(v_cls_1190_);
v_tag_1256_ = 1;
struct lean_results_1 _res = {v___y_1201_, v_tag_1256_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9___boxed(lean_object* v_cls_1257_, lean_object* v_msg_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_){
_start:
{
lean_object* v_res_1264_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9(v_cls_1257_, v_msg_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_);
v_res_1264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1264_, 0, _res.v0);
}
lean_dec(v___y_1262_);
lean_dec_ref(v___y_1261_);
lean_dec(v___y_1260_);
lean_dec_ref(v___y_1259_);
return v_res_1264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0(lean_object* v_name_1266_, lean_object* v___x_1267_, lean_object* v___x_1268_, uint8_t v___x_1269_, lean_object* v_value_1270_, lean_object* v_code_1271_, uint8_t v_safe_1272_, uint8_t v_recursive_1273_, lean_object* v_inlineAttr_x3f_1274_, lean_object* v_params_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
lean_object* v___x_1281_; uint8_t v___x_1282_; lean_object* v___x_1283_; lean_object* v___y_1284_; uint8_t v___y_1285_; 
lean_inc(v___x_1267_);
v___x_1281_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1281_, 0, v_name_1266_);
lean_ctor_set(v___x_1281_, 1, v___x_1267_);
lean_ctor_set(v___x_1281_, 2, v___x_1268_);
lean_ctor_set_uint8(v___x_1281_, sizeof(void*)*3, v___x_1269_);
v___x_1282_ = 0;
v___x_1283_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0___closed__0));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__2___redArg(v___x_1283_, v_value_1270_, v___x_1281_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_);
v___y_1284_ = _res.v0;
v___y_1285_ = _res.v1;
}
lean_dec_ref_known(v___x_1281_, 3);
if (v___y_1285_ == 0)
{
lean_object* v___y_1286_; uint8_t v___y_1287_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferType(v___x_1282_, v_code_1271_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_);
v___y_1286_ = _res.v0;
v___y_1287_ = _res.v1;
}
if (v___y_1287_ == 0)
{
lean_object* v___y_1288_; uint8_t v___y_1289_; 
lean_inc_ref(v_params_1275_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkForallParams(v___x_1282_, v_params_1275_, v___y_1286_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_);
v___y_1288_ = _res.v0;
v___y_1289_ = _res.v1;
}
lean_dec(v___y_1286_);
if (v___y_1289_ == 0)
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___y_1293_; uint8_t v___y_1294_; 
v___x_1290_ = lean_box(0);
v___x_1291_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1291_, 0, v___x_1267_);
lean_ctor_set(v___x_1291_, 1, v___x_1290_);
lean_ctor_set(v___x_1291_, 2, v___y_1288_);
lean_ctor_set(v___x_1291_, 3, v_params_1275_);
lean_ctor_set_uint8(v___x_1291_, sizeof(void*)*4, v_safe_1272_);
v___x_1292_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1292_, 0, v___x_1291_);
lean_ctor_set(v___x_1292_, 1, v___y_1284_);
lean_ctor_set(v___x_1292_, 2, v_inlineAttr_x3f_1274_);
lean_ctor_set_uint8(v___x_1292_, sizeof(void*)*3, v_recursive_1273_);
lean_inc_ref(v___x_1292_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveMono___redArg(v___x_1292_, v___y_1279_);
v___y_1293_ = _res.v0;
v___y_1294_ = _res.v1;
}
if (v___y_1294_ == 0)
{
uint8_t v_tag_1295_; 
lean_dec(v___y_1293_);
v_tag_1295_ = 0;
struct lean_results_1 _res = {v___x_1292_, v_tag_1295_};
return _res;
}
else
{
uint8_t v_tag_1296_; 
lean_dec_ref_known(v___x_1292_, 3);
v_tag_1296_ = 1;
struct lean_results_1 _res = {v___y_1293_, v_tag_1296_};
return _res;
}
}
else
{
uint8_t v_tag_1297_; 
lean_dec(v___y_1284_);
lean_dec_ref(v_params_1275_);
lean_dec(v_inlineAttr_x3f_1274_);
lean_dec(v___x_1267_);
v_tag_1297_ = 1;
struct lean_results_1 _res = {v___y_1288_, v_tag_1297_};
return _res;
}
}
else
{
uint8_t v_tag_1298_; 
lean_dec(v___y_1284_);
lean_dec_ref(v_params_1275_);
lean_dec(v_inlineAttr_x3f_1274_);
lean_dec(v___x_1267_);
v_tag_1298_ = 1;
struct lean_results_1 _res = {v___y_1286_, v_tag_1298_};
return _res;
}
}
else
{
uint8_t v_tag_1299_; 
lean_dec_ref(v_params_1275_);
lean_dec(v_inlineAttr_x3f_1274_);
lean_dec_ref(v_code_1271_);
lean_dec(v___x_1267_);
v_tag_1299_ = 1;
struct lean_results_1 _res = {v___y_1284_, v_tag_1299_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0___boxed(lean_object* v_name_1300_, lean_object* v___x_1301_, lean_object* v___x_1302_, lean_object* v___x_1303_, lean_object* v_value_1304_, lean_object* v_code_1305_, lean_object* v_safe_1306_, lean_object* v_recursive_1307_, lean_object* v_inlineAttr_x3f_1308_, lean_object* v_params_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
uint8_t v___x_9724__boxed_1315_; uint8_t v_safe_boxed_1316_; uint8_t v_recursive_boxed_1317_; lean_object* v_res_1318_; 
v___x_9724__boxed_1315_ = lean_unbox(v___x_1303_);
v_safe_boxed_1316_ = lean_unbox(v_safe_1306_);
v_recursive_boxed_1317_ = lean_unbox(v_recursive_1307_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0(v_name_1300_, v___x_1301_, v___x_1302_, v___x_9724__boxed_1315_, v_value_1304_, v_code_1305_, v_safe_boxed_1316_, v_recursive_boxed_1317_, v_inlineAttr_x3f_1308_, v_params_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
v_res_1318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1318_, 0, _res.v0);
}
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
return v_res_1318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1(lean_object* v___x_1325_, uint8_t v___x_1326_, lean_object* v_name_1327_, lean_object* v_levelParams_1328_, lean_object* v_type_1329_, lean_object* v_a_1330_, uint8_t v_safe_1331_, uint8_t v___x_1332_, lean_object* v_____r_1333_, lean_object* v_args_1334_, uint8_t v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___y_1345_; uint8_t v___y_1346_; 
v___x_1342_ = lean_box(0);
v___x_1343_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1325_);
lean_ctor_set(v___x_1343_, 1, v___x_1342_);
lean_ctor_set(v___x_1343_, 2, v_args_1334_);
v___x_1344_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_1326_, v___x_1343_, v___x_1344_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
v___y_1345_ = _res.v0;
v___y_1346_ = _res.v1;
}
if (v___y_1346_ == 0)
{
lean_object* v_fvarId_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___y_1354_; uint8_t v___y_1355_; 
v_fvarId_1347_ = lean_ctor_get(v___y_1345_, 0);
lean_inc(v_fvarId_1347_);
v___x_1348_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1348_, 0, v_fvarId_1347_);
v___x_1349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1349_, 0, v___y_1345_);
lean_ctor_set(v___x_1349_, 1, v___x_1348_);
v___x_1350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
v___x_1351_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1351_, 0, v_name_1327_);
lean_ctor_set(v___x_1351_, 1, v_levelParams_1328_);
lean_ctor_set(v___x_1351_, 2, v_type_1329_);
lean_ctor_set(v___x_1351_, 3, v_a_1330_);
lean_ctor_set_uint8(v___x_1351_, sizeof(void*)*4, v_safe_1331_);
v___x_1352_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___closed__2));
v___x_1353_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1353_, 0, v___x_1351_);
lean_ctor_set(v___x_1353_, 1, v___x_1350_);
lean_ctor_set(v___x_1353_, 2, v___x_1352_);
lean_ctor_set_uint8(v___x_1353_, sizeof(void*)*3, v___x_1332_);
lean_inc_ref(v___x_1353_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_saveMono___redArg(v___x_1353_, v___y_1340_);
v___y_1354_ = _res.v0;
v___y_1355_ = _res.v1;
}
if (v___y_1355_ == 0)
{
uint8_t v_tag_1356_; 
lean_dec(v___y_1354_);
v_tag_1356_ = 0;
struct lean_results_1 _res = {v___x_1353_, v_tag_1356_};
return _res;
}
else
{
uint8_t v_tag_1357_; 
lean_dec_ref_known(v___x_1353_, 3);
v_tag_1357_ = 1;
struct lean_results_1 _res = {v___y_1354_, v_tag_1357_};
return _res;
}
}
else
{
uint8_t v_tag_1358_; 
lean_dec_ref(v_a_1330_);
lean_dec_ref(v_type_1329_);
lean_dec(v_levelParams_1328_);
lean_dec(v_name_1327_);
v_tag_1358_ = 1;
struct lean_results_1 _res = {v___y_1345_, v_tag_1358_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1___boxed(lean_object** _args){
lean_object* v___x_1359_ = _args[0];
lean_object* v___x_1360_ = _args[1];
lean_object* v_name_1361_ = _args[2];
lean_object* v_levelParams_1362_ = _args[3];
lean_object* v_type_1363_ = _args[4];
lean_object* v_a_1364_ = _args[5];
lean_object* v_safe_1365_ = _args[6];
lean_object* v___x_1366_ = _args[7];
lean_object* v_____r_1367_ = _args[8];
lean_object* v_args_1368_ = _args[9];
lean_object* v___y_1369_ = _args[10];
lean_object* v___y_1370_ = _args[11];
lean_object* v___y_1371_ = _args[12];
lean_object* v___y_1372_ = _args[13];
lean_object* v___y_1373_ = _args[14];
lean_object* v___y_1374_ = _args[15];
lean_object* v___y_1375_ = _args[16];
_start:
{
uint8_t v___x_9806__boxed_1376_; uint8_t v_safe_boxed_1377_; uint8_t v___x_9808__boxed_1378_; uint8_t v___y_9810__boxed_1379_; lean_object* v_res_1380_; 
v___x_9806__boxed_1376_ = lean_unbox(v___x_1360_);
v_safe_boxed_1377_ = lean_unbox(v_safe_1365_);
v___x_9808__boxed_1378_ = lean_unbox(v___x_1366_);
v___y_9810__boxed_1379_ = lean_unbox(v___y_1369_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1(v___x_1359_, v___x_9806__boxed_1376_, v_name_1361_, v_levelParams_1362_, v_type_1363_, v_a_1364_, v_safe_boxed_1377_, v___x_9808__boxed_1378_, v_____r_1367_, v_args_1368_, v___y_9810__boxed_1379_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
v_res_1380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1380_, 0, _res.v0);
}
lean_dec(v___y_1374_);
lean_dec_ref(v___y_1373_);
lean_dec(v___y_1372_);
lean_dec_ref(v___y_1371_);
lean_dec(v___y_1370_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__10(lean_object* v_x_1381_, lean_object* v_x_1382_){
_start:
{
if (!lean_is_scalar(v_x_1382_))
{
lean_object* v_key_1383_; lean_object* v_tail_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v_key_1383_ = lean_ctor_get(v_x_1382_, 0);
v_tail_1384_ = lean_ctor_get(v_x_1382_, 2);
v___x_1385_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__10(v_x_1381_, v_tail_1384_);
lean_inc(v_key_1383_);
v___x_1386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1386_, 0, v_key_1383_);
lean_ctor_set(v___x_1386_, 1, v___x_1385_);
return v___x_1386_;
}
else
{
lean_inc(v_x_1381_);
return v_x_1381_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__10___boxed(lean_object* v_x_1387_, lean_object* v_x_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__10(v_x_1387_, v_x_1388_);
lean_dec(v_x_1388_);
lean_dec(v_x_1387_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__11(lean_object* v_as_1390_, size_t v_i_1391_, size_t v_stop_1392_, lean_object* v_b_1393_){
_start:
{
uint8_t v___x_1394_; 
v___x_1394_ = lean_usize_dec_eq(v_i_1391_, v_stop_1392_);
if (v___x_1394_ == 0)
{
size_t v___x_1395_; size_t v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; 
v___x_1395_ = ((size_t)1ULL);
v___x_1396_ = lean_usize_sub(v_i_1391_, v___x_1395_);
v___x_1397_ = lean_array_uget_borrowed(v_as_1390_, v___x_1396_);
v___x_1398_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__10(v_b_1393_, v___x_1397_);
lean_dec(v_b_1393_);
v_i_1391_ = v___x_1396_;
v_b_1393_ = v___x_1398_;
goto _start;
}
else
{
return v_b_1393_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__11___boxed(lean_object* v_as_1400_, lean_object* v_i_1401_, lean_object* v_stop_1402_, lean_object* v_b_1403_){
_start:
{
size_t v_i_boxed_1404_; size_t v_stop_boxed_1405_; lean_object* v_res_1406_; 
v_i_boxed_1404_ = lean_unbox_usize(v_i_1401_);
lean_dec(v_i_1401_);
v_stop_boxed_1405_ = lean_unbox_usize(v_stop_1402_);
lean_dec(v_stop_1402_);
v_res_1406_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__11(v_as_1400_, v_i_boxed_1404_, v_stop_boxed_1405_, v_b_1403_);
lean_dec_ref(v_as_1400_);
return v_res_1406_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg(lean_object* v_m_1407_, lean_object* v_a_1408_){
_start:
{
lean_object* v_buckets_1409_; lean_object* v___x_1410_; uint64_t v___x_1411_; uint64_t v___x_1412_; uint64_t v___x_1413_; uint64_t v_fold_1414_; uint64_t v___x_1415_; uint64_t v___x_1416_; uint64_t v___x_1417_; size_t v___x_1418_; size_t v___x_1419_; size_t v___x_1420_; size_t v___x_1421_; size_t v___x_1422_; lean_object* v___x_1423_; uint8_t v___x_1424_; 
v_buckets_1409_ = lean_ctor_get(v_m_1407_, 1);
v___x_1410_ = lean_array_get_size(v_buckets_1409_);
v___x_1411_ = l_Lean_instHashableFVarId_hash(v_a_1408_);
v___x_1412_ = 32ULL;
v___x_1413_ = lean_uint64_shift_right(v___x_1411_, v___x_1412_);
v_fold_1414_ = lean_uint64_xor(v___x_1411_, v___x_1413_);
v___x_1415_ = 16ULL;
v___x_1416_ = lean_uint64_shift_right(v_fold_1414_, v___x_1415_);
v___x_1417_ = lean_uint64_xor(v_fold_1414_, v___x_1416_);
v___x_1418_ = lean_uint64_to_usize(v___x_1417_);
v___x_1419_ = lean_usize_of_nat(v___x_1410_);
v___x_1420_ = ((size_t)1ULL);
v___x_1421_ = lean_usize_sub(v___x_1419_, v___x_1420_);
v___x_1422_ = lean_usize_land(v___x_1418_, v___x_1421_);
v___x_1423_ = lean_array_uget_borrowed(v_buckets_1409_, v___x_1422_);
v___x_1424_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Compiler_LCNF_FindUsed_visitFVar_spec__1_spec__1___redArg(v_a_1408_, v___x_1423_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg___boxed(lean_object* v_m_1425_, lean_object* v_a_1426_){
_start:
{
uint8_t v_res_1427_; lean_object* v_r_1428_; 
v_res_1427_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg(v_m_1425_, v_a_1426_);
lean_dec(v_a_1426_);
lean_dec_ref(v_m_1425_);
v_r_1428_ = lean_box(v_res_1427_);
return v_r_1428_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__6(lean_object* v_a_1429_, lean_object* v_as_1430_, size_t v_i_1431_, size_t v_stop_1432_, lean_object* v_b_1433_){
_start:
{
lean_object* v___y_1435_; uint8_t v___x_1439_; 
v___x_1439_ = lean_usize_dec_eq(v_i_1431_, v_stop_1432_);
if (v___x_1439_ == 0)
{
lean_object* v___x_1440_; lean_object* v_fvarId_1441_; uint8_t v___x_1442_; 
v___x_1440_ = lean_array_uget_borrowed(v_as_1430_, v_i_1431_);
v_fvarId_1441_ = lean_ctor_get(v___x_1440_, 0);
v___x_1442_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg(v_a_1429_, v_fvarId_1441_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; 
lean_inc(v___x_1440_);
v___x_1443_ = lean_array_push(v_b_1433_, v___x_1440_);
v___y_1435_ = v___x_1443_;
goto v___jp_1434_;
}
else
{
v___y_1435_ = v_b_1433_;
goto v___jp_1434_;
}
}
else
{
return v_b_1433_;
}
v___jp_1434_:
{
size_t v___x_1436_; size_t v___x_1437_; 
v___x_1436_ = ((size_t)1ULL);
v___x_1437_ = lean_usize_add(v_i_1431_, v___x_1436_);
v_i_1431_ = v___x_1437_;
v_b_1433_ = v___y_1435_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__6___boxed(lean_object* v_a_1444_, lean_object* v_as_1445_, lean_object* v_i_1446_, lean_object* v_stop_1447_, lean_object* v_b_1448_){
_start:
{
size_t v_i_boxed_1449_; size_t v_stop_boxed_1450_; lean_object* v_res_1451_; 
v_i_boxed_1449_ = lean_unbox_usize(v_i_1446_);
lean_dec(v_i_1446_);
v_stop_boxed_1450_ = lean_unbox_usize(v_stop_1447_);
lean_dec(v_stop_1447_);
v_res_1451_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__6(v_a_1444_, v_as_1445_, v_i_boxed_1449_, v_stop_boxed_1450_, v_b_1448_);
lean_dec_ref(v_as_1445_);
lean_dec_ref(v_a_1444_);
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__8(lean_object* v_a_1452_, lean_object* v_a_1453_){
_start:
{
if (!lean_is_scalar(v_a_1452_))
{
lean_object* v_head_1455_; lean_object* v_tail_1456_; lean_object* v___x_1458_; uint8_t v_isShared_1459_; uint8_t v_isSharedCheck_1465_; 
v_head_1455_ = lean_ctor_get(v_a_1452_, 0);
v_tail_1456_ = lean_ctor_get(v_a_1452_, 1);
v_isSharedCheck_1465_ = !lean_is_exclusive(v_a_1452_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1458_ = v_a_1452_;
v_isShared_1459_ = v_isSharedCheck_1465_;
goto v_resetjp_1457_;
}
else
{
lean_inc(v_tail_1456_);
lean_inc(v_head_1455_);
lean_dec(v_a_1452_);
v___x_1458_ = lean_box(0);
v_isShared_1459_ = v_isSharedCheck_1465_;
goto v_resetjp_1457_;
}
v_resetjp_1457_:
{
lean_object* v___x_1460_; lean_object* v___x_1462_; 
v___x_1460_ = l_Lean_MessageData_ofExpr(v_head_1455_);
if (v_isShared_1459_ == 0)
{
lean_ctor_set(v___x_1458_, 1, v_a_1453_);
lean_ctor_set(v___x_1458_, 0, v___x_1460_);
v___x_1462_ = v___x_1458_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1464_, 1, v_a_1453_);
v___x_1462_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
v_a_1452_ = v_tail_1456_;
v_a_1453_ = v___x_1462_;
goto _start;
}
}
}
else
{
lean_object* v___x_1454_; 
v___x_1454_ = l_List_reverse___redArg(v_a_1453_);
return v___x_1454_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4___redArg(lean_object* v_as_1466_, size_t v_sz_1467_, size_t v_i_1468_, lean_object* v_b_1469_){
_start:
{
lean_object* v_a_1472_; uint8_t v___x_1477_; 
v___x_1477_ = lean_usize_dec_lt(v_i_1468_, v_sz_1467_);
if (v___x_1477_ == 0)
{
uint8_t v_tag_1478_; 
v_tag_1478_ = 0;
struct lean_results_1 _res = {v_b_1469_, v_tag_1478_};
return _res;
}
else
{
lean_object* v_snd_1479_; lean_object* v_fst_1480_; lean_object* v___x_1482_; uint8_t v_isShared_1483_; uint8_t v_isSharedCheck_1515_; 
v_snd_1479_ = lean_ctor_get(v_b_1469_, 1);
v_fst_1480_ = lean_ctor_get(v_b_1469_, 0);
v_isSharedCheck_1515_ = !lean_is_exclusive(v_b_1469_);
if (v_isSharedCheck_1515_ == 0)
{
v___x_1482_ = v_b_1469_;
v_isShared_1483_ = v_isSharedCheck_1515_;
goto v_resetjp_1481_;
}
else
{
lean_inc(v_snd_1479_);
lean_inc(v_fst_1480_);
lean_dec(v_b_1469_);
v___x_1482_ = lean_box(0);
v_isShared_1483_ = v_isSharedCheck_1515_;
goto v_resetjp_1481_;
}
v_resetjp_1481_:
{
lean_object* v_array_1484_; lean_object* v_start_1485_; lean_object* v_stop_1486_; uint8_t v___x_1487_; 
v_array_1484_ = lean_ctor_get(v_snd_1479_, 0);
v_start_1485_ = lean_ctor_get(v_snd_1479_, 1);
v_stop_1486_ = lean_ctor_get(v_snd_1479_, 2);
v___x_1487_ = lean_nat_dec_lt(v_start_1485_, v_stop_1486_);
if (v___x_1487_ == 0)
{
lean_object* v___x_1489_; 
if (v_isShared_1483_ == 0)
{
v___x_1489_ = v___x_1482_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v_fst_1480_);
lean_ctor_set(v_reuseFailAlloc_1491_, 1, v_snd_1479_);
v___x_1489_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
uint8_t v_tag_1490_; 
v_tag_1490_ = 0;
struct lean_results_1 _res = {v___x_1489_, v_tag_1490_};
return _res;
}
}
else
{
lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1511_; 
lean_inc(v_stop_1486_);
lean_inc(v_start_1485_);
lean_inc_ref(v_array_1484_);
v_isSharedCheck_1511_ = !lean_is_exclusive(v_snd_1479_);
if (v_isSharedCheck_1511_ == 0)
{
lean_object* v_unused_1512_; lean_object* v_unused_1513_; lean_object* v_unused_1514_; 
v_unused_1512_ = lean_ctor_get(v_snd_1479_, 2);
lean_dec(v_unused_1512_);
v_unused_1513_ = lean_ctor_get(v_snd_1479_, 1);
lean_dec(v_unused_1513_);
v_unused_1514_ = lean_ctor_get(v_snd_1479_, 0);
lean_dec(v_unused_1514_);
v___x_1493_ = v_snd_1479_;
v_isShared_1494_ = v_isSharedCheck_1511_;
goto v_resetjp_1492_;
}
else
{
lean_dec(v_snd_1479_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1511_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v_a_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1500_; 
v_a_1495_ = lean_array_uget_borrowed(v_as_1466_, v_i_1468_);
v___x_1496_ = lean_array_fget(v_array_1484_, v_start_1485_);
v___x_1497_ = lean_unsigned_to_nat(1u);
v___x_1498_ = lean_nat_add(v_start_1485_, v___x_1497_);
lean_dec(v_start_1485_);
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 1, v___x_1498_);
v___x_1500_ = v___x_1493_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v_array_1484_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v___x_1498_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v_stop_1486_);
v___x_1500_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
uint8_t v___x_1501_; 
v___x_1501_ = lean_unbox(v_a_1495_);
if (v___x_1501_ == 0)
{
lean_object* v___x_1503_; 
lean_dec(v___x_1496_);
if (v_isShared_1483_ == 0)
{
lean_ctor_set(v___x_1482_, 1, v___x_1500_);
v___x_1503_ = v___x_1482_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_fst_1480_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v___x_1500_);
v___x_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
v_a_1472_ = v___x_1503_;
goto v___jp_1471_;
}
}
else
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1508_; 
v___x_1505_ = l_Lean_Compiler_LCNF_Param_toArg___redArg(v___x_1496_);
lean_dec(v___x_1496_);
v___x_1506_ = lean_array_push(v_fst_1480_, v___x_1505_);
if (v_isShared_1483_ == 0)
{
lean_ctor_set(v___x_1482_, 1, v___x_1500_);
lean_ctor_set(v___x_1482_, 0, v___x_1506_);
v___x_1508_ = v___x_1482_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1506_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v___x_1500_);
v___x_1508_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
v_a_1472_ = v___x_1508_;
goto v___jp_1471_;
}
}
}
}
}
}
}
v___jp_1471_:
{
size_t v___x_1473_; size_t v___x_1474_; 
v___x_1473_ = ((size_t)1ULL);
v___x_1474_ = lean_usize_add(v_i_1468_, v___x_1473_);
v_i_1468_ = v___x_1474_;
v_b_1469_ = v_a_1472_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4___redArg___boxed(lean_object* v_as_1516_, lean_object* v_sz_1517_, lean_object* v_i_1518_, lean_object* v_b_1519_, lean_object* v___y_1520_){
_start:
{
size_t v_sz_boxed_1521_; size_t v_i_boxed_1522_; lean_object* v_res_1523_; 
v_sz_boxed_1521_ = lean_unbox_usize(v_sz_1517_);
lean_dec(v_sz_1517_);
v_i_boxed_1522_ = lean_unbox_usize(v_i_1518_);
lean_dec(v_i_1518_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4___redArg(v_as_1516_, v_sz_boxed_1521_, v_i_boxed_1522_, v_b_1519_);
v_res_1523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1523_, 0, _res.v0);
}
lean_dec_ref(v_as_1516_);
return v_res_1523_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__3(size_t v_sz_1524_, size_t v_i_1525_, lean_object* v_bs_1526_, uint8_t v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_){
_start:
{
uint8_t v___x_1534_; 
v___x_1534_ = lean_usize_dec_lt(v_i_1525_, v_sz_1524_);
if (v___x_1534_ == 0)
{
uint8_t v_tag_1535_; 
v_tag_1535_ = 0;
struct lean_results_1 _res = {v_bs_1526_, v_tag_1535_};
return _res;
}
else
{
uint8_t v___x_1536_; lean_object* v_v_1537_; lean_object* v___x_1538_; lean_object* v_bs_x27_1539_; lean_object* v___y_1540_; uint8_t v___y_1541_; 
v___x_1536_ = 0;
v_v_1537_ = lean_array_uget(v_bs_1526_, v_i_1525_);
v___x_1538_ = lean_unsigned_to_nat(0u);
v_bs_x27_1539_ = lean_array_uset(v_bs_1526_, v_i_1525_, v___x_1538_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeParam(v___x_1536_, v_v_1537_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
size_t v___x_1542_; size_t v___x_1543_; lean_object* v___x_1544_; 
v___x_1542_ = ((size_t)1ULL);
v___x_1543_ = lean_usize_add(v_i_1525_, v___x_1542_);
v___x_1544_ = lean_array_uset(v_bs_x27_1539_, v_i_1525_, v___y_1540_);
v_i_1525_ = v___x_1543_;
v_bs_1526_ = v___x_1544_;
goto _start;
}
else
{
uint8_t v_tag_1547_; 
lean_dec_ref(v_bs_x27_1539_);
v_tag_1547_ = 1;
struct lean_results_1 _res = {v___y_1540_, v_tag_1547_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__3___boxed(lean_object* v_sz_1548_, lean_object* v_i_1549_, lean_object* v_bs_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_){
_start:
{
size_t v_sz_boxed_1558_; size_t v_i_boxed_1559_; uint8_t v___y_10078__boxed_1560_; lean_object* v_res_1561_; 
v_sz_boxed_1558_ = lean_unbox_usize(v_sz_1548_);
lean_dec(v_sz_1548_);
v_i_boxed_1559_ = lean_unbox_usize(v_i_1549_);
lean_dec(v_i_1549_);
v___y_10078__boxed_1560_ = lean_unbox(v___y_1551_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__3(v_sz_boxed_1558_, v_i_boxed_1559_, v_bs_1550_, v___y_10078__boxed_1560_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_);
v_res_1561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1561_, 0, _res.v0);
}
lean_dec(v___y_1556_);
lean_dec_ref(v___y_1555_);
lean_dec(v___y_1554_);
lean_dec_ref(v___y_1553_);
lean_dec(v___y_1552_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__7(lean_object* v_a_1562_, lean_object* v_a_1563_){
_start:
{
if (!lean_is_scalar(v_a_1562_))
{
lean_object* v_head_1565_; lean_object* v_tail_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1575_; 
v_head_1565_ = lean_ctor_get(v_a_1562_, 0);
v_tail_1566_ = lean_ctor_get(v_a_1562_, 1);
v_isSharedCheck_1575_ = !lean_is_exclusive(v_a_1562_);
if (v_isSharedCheck_1575_ == 0)
{
v___x_1568_ = v_a_1562_;
v_isShared_1569_ = v_isSharedCheck_1575_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_tail_1566_);
lean_inc(v_head_1565_);
lean_dec(v_a_1562_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1575_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1570_; lean_object* v___x_1572_; 
v___x_1570_ = l_Lean_mkFVar(v_head_1565_);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 1, v_a_1563_);
lean_ctor_set(v___x_1568_, 0, v___x_1570_);
v___x_1572_ = v___x_1568_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v___x_1570_);
lean_ctor_set(v_reuseFailAlloc_1574_, 1, v_a_1563_);
v___x_1572_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
v_a_1562_ = v_tail_1566_;
v_a_1563_ = v___x_1572_;
goto _start;
}
}
}
else
{
lean_object* v___x_1564_; 
v___x_1564_ = l_List_reverse___redArg(v_a_1563_);
return v___x_1564_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5_spec__6(lean_object* v_a_1576_, lean_object* v_as_1577_, size_t v_i_1578_, size_t v_stop_1579_, lean_object* v_b_1580_){
_start:
{
lean_object* v___y_1582_; uint8_t v___x_1586_; 
v___x_1586_ = lean_usize_dec_eq(v_i_1578_, v_stop_1579_);
if (v___x_1586_ == 0)
{
lean_object* v___x_1587_; lean_object* v_fvarId_1588_; uint8_t v___x_1589_; 
v___x_1587_ = lean_array_uget_borrowed(v_as_1577_, v_i_1578_);
v_fvarId_1588_ = lean_ctor_get(v___x_1587_, 0);
v___x_1589_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg(v_a_1576_, v_fvarId_1588_);
if (v___x_1589_ == 0)
{
v___y_1582_ = v_b_1580_;
goto v___jp_1581_;
}
else
{
lean_object* v___x_1590_; 
lean_inc(v___x_1587_);
v___x_1590_ = lean_array_push(v_b_1580_, v___x_1587_);
v___y_1582_ = v___x_1590_;
goto v___jp_1581_;
}
}
else
{
return v_b_1580_;
}
v___jp_1581_:
{
size_t v___x_1583_; size_t v___x_1584_; 
v___x_1583_ = ((size_t)1ULL);
v___x_1584_ = lean_usize_add(v_i_1578_, v___x_1583_);
v_i_1578_ = v___x_1584_;
v_b_1580_ = v___y_1582_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5_spec__6___boxed(lean_object* v_a_1591_, lean_object* v_as_1592_, lean_object* v_i_1593_, lean_object* v_stop_1594_, lean_object* v_b_1595_){
_start:
{
size_t v_i_boxed_1596_; size_t v_stop_boxed_1597_; lean_object* v_res_1598_; 
v_i_boxed_1596_ = lean_unbox_usize(v_i_1593_);
lean_dec(v_i_1593_);
v_stop_boxed_1597_ = lean_unbox_usize(v_stop_1594_);
lean_dec(v_stop_1594_);
v_res_1598_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5_spec__6(v_a_1591_, v_as_1592_, v_i_boxed_1596_, v_stop_boxed_1597_, v_b_1595_);
lean_dec_ref(v_as_1592_);
lean_dec_ref(v_a_1591_);
return v_res_1598_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5(lean_object* v_a_1599_, lean_object* v_as_1600_, size_t v_i_1601_, size_t v_stop_1602_, lean_object* v_b_1603_){
_start:
{
lean_object* v___y_1605_; uint8_t v___x_1609_; 
v___x_1609_ = lean_usize_dec_eq(v_i_1601_, v_stop_1602_);
if (v___x_1609_ == 0)
{
lean_object* v___x_1610_; lean_object* v_fvarId_1611_; uint8_t v___x_1612_; 
v___x_1610_ = lean_array_uget_borrowed(v_as_1600_, v_i_1601_);
v_fvarId_1611_ = lean_ctor_get(v___x_1610_, 0);
v___x_1612_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg(v_a_1599_, v_fvarId_1611_);
if (v___x_1612_ == 0)
{
v___y_1605_ = v_b_1603_;
goto v___jp_1604_;
}
else
{
lean_object* v___x_1613_; 
lean_inc(v___x_1610_);
v___x_1613_ = lean_array_push(v_b_1603_, v___x_1610_);
v___y_1605_ = v___x_1613_;
goto v___jp_1604_;
}
}
else
{
return v_b_1603_;
}
v___jp_1604_:
{
size_t v___x_1606_; size_t v___x_1607_; lean_object* v___x_1608_; 
v___x_1606_ = ((size_t)1ULL);
v___x_1607_ = lean_usize_add(v_i_1601_, v___x_1606_);
v___x_1608_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5_spec__6(v_a_1599_, v_as_1600_, v___x_1607_, v_stop_1602_, v___y_1605_);
return v___x_1608_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5___boxed(lean_object* v_a_1614_, lean_object* v_as_1615_, lean_object* v_i_1616_, lean_object* v_stop_1617_, lean_object* v_b_1618_){
_start:
{
size_t v_i_boxed_1619_; size_t v_stop_boxed_1620_; lean_object* v_res_1621_; 
v_i_boxed_1619_ = lean_unbox_usize(v_i_1616_);
lean_dec(v_i_1616_);
v_stop_boxed_1620_ = lean_unbox_usize(v_stop_1617_);
lean_dec(v_stop_1617_);
v_res_1621_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5(v_a_1614_, v_as_1615_, v_i_boxed_1619_, v_stop_boxed_1620_, v_b_1618_);
lean_dec_ref(v_as_1615_);
lean_dec_ref(v_a_1614_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1_spec__1(lean_object* v_a_1622_, size_t v_sz_1623_, size_t v_i_1624_, lean_object* v_bs_1625_){
_start:
{
uint8_t v___x_1626_; 
v___x_1626_ = lean_usize_dec_lt(v_i_1624_, v_sz_1623_);
if (v___x_1626_ == 0)
{
return v_bs_1625_;
}
else
{
lean_object* v_v_1627_; lean_object* v_fvarId_1628_; lean_object* v___x_1629_; lean_object* v_bs_x27_1630_; uint8_t v___x_1631_; size_t v___x_1632_; size_t v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
v_v_1627_ = lean_array_uget_borrowed(v_bs_1625_, v_i_1624_);
v_fvarId_1628_ = lean_ctor_get(v_v_1627_, 0);
lean_inc(v_fvarId_1628_);
v___x_1629_ = lean_unsigned_to_nat(0u);
v_bs_x27_1630_ = lean_array_uset(v_bs_1625_, v_i_1624_, v___x_1629_);
v___x_1631_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg(v_a_1622_, v_fvarId_1628_);
lean_dec(v_fvarId_1628_);
v___x_1632_ = ((size_t)1ULL);
v___x_1633_ = lean_usize_add(v_i_1624_, v___x_1632_);
v___x_1634_ = lean_box(v___x_1631_);
v___x_1635_ = lean_array_uset(v_bs_x27_1630_, v_i_1624_, v___x_1634_);
v_i_1624_ = v___x_1633_;
v_bs_1625_ = v___x_1635_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1_spec__1___boxed(lean_object* v_a_1637_, lean_object* v_sz_1638_, lean_object* v_i_1639_, lean_object* v_bs_1640_){
_start:
{
size_t v_sz_boxed_1641_; size_t v_i_boxed_1642_; lean_object* v_res_1643_; 
v_sz_boxed_1641_ = lean_unbox_usize(v_sz_1638_);
lean_dec(v_sz_1638_);
v_i_boxed_1642_ = lean_unbox_usize(v_i_1639_);
lean_dec(v_i_1639_);
v_res_1643_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1_spec__1(v_a_1637_, v_sz_boxed_1641_, v_i_boxed_1642_, v_bs_1640_);
lean_dec_ref(v_a_1637_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1(lean_object* v_a_1644_, size_t v_sz_1645_, size_t v_i_1646_, lean_object* v_bs_1647_){
_start:
{
uint8_t v___x_1648_; 
v___x_1648_ = lean_usize_dec_lt(v_i_1646_, v_sz_1645_);
if (v___x_1648_ == 0)
{
return v_bs_1647_;
}
else
{
lean_object* v_v_1649_; lean_object* v_fvarId_1650_; lean_object* v___x_1651_; lean_object* v_bs_x27_1652_; uint8_t v___x_1653_; size_t v___x_1654_; size_t v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; 
v_v_1649_ = lean_array_uget_borrowed(v_bs_1647_, v_i_1646_);
v_fvarId_1650_ = lean_ctor_get(v_v_1649_, 0);
lean_inc(v_fvarId_1650_);
v___x_1651_ = lean_unsigned_to_nat(0u);
v_bs_x27_1652_ = lean_array_uset(v_bs_1647_, v_i_1646_, v___x_1651_);
v___x_1653_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg(v_a_1644_, v_fvarId_1650_);
lean_dec(v_fvarId_1650_);
v___x_1654_ = ((size_t)1ULL);
v___x_1655_ = lean_usize_add(v_i_1646_, v___x_1654_);
v___x_1656_ = lean_box(v___x_1653_);
v___x_1657_ = lean_array_uset(v_bs_x27_1652_, v_i_1646_, v___x_1656_);
v___x_1658_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1_spec__1(v_a_1644_, v_sz_1645_, v___x_1655_, v___x_1657_);
return v___x_1658_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1___boxed(lean_object* v_a_1659_, lean_object* v_sz_1660_, lean_object* v_i_1661_, lean_object* v_bs_1662_){
_start:
{
size_t v_sz_boxed_1663_; size_t v_i_boxed_1664_; lean_object* v_res_1665_; 
v_sz_boxed_1663_ = lean_unbox_usize(v_sz_1660_);
lean_dec(v_sz_1660_);
v_i_boxed_1664_ = lean_unbox_usize(v_i_1661_);
lean_dec(v_i_1661_);
v_res_1665_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1(v_a_1659_, v_sz_boxed_1663_, v_i_boxed_1664_, v_bs_1662_);
lean_dec_ref(v_a_1659_);
return v_res_1665_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__0(void){
_start:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1666_ = lean_box(0);
v___x_1667_ = lean_unsigned_to_nat(16u);
v___x_1668_ = lean_mk_array(v___x_1667_, v___x_1666_);
return v___x_1668_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__1(void){
_start:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1669_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__0, &l_Lean_Compiler_LCNF_Decl_reduceArity___closed__0_once, _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__0);
v___x_1670_ = lean_unsigned_to_nat(0u);
v___x_1671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1670_);
lean_ctor_set(v___x_1671_, 1, v___x_1669_);
return v___x_1671_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__7(void){
_start:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1680_ = lean_box(0);
v___x_1681_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__6));
v___x_1682_ = l_Lean_Expr_const___override(v___x_1681_, v___x_1680_);
return v___x_1682_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__15(void){
_start:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1694_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__12));
v___x_1695_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__14));
v___x_1696_ = l_Lean_Name_append(v___x_1695_, v___x_1694_);
return v___x_1696_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__17(void){
_start:
{
lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1698_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__16));
v___x_1699_ = l_Lean_stringToMessageData(v___x_1698_);
return v___x_1699_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_reduceArity(lean_object* v_decl_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_){
_start:
{
lean_object* v___y_1707_; lean_object* v___y_1708_; lean_object* v___y_1709_; lean_object* v___y_1710_; uint8_t v___y_1711_; lean_object* v___y_1712_; lean_object* v_value_1725_; 
v_value_1725_ = lean_ctor_get(v_decl_1700_, 1);
if (lean_ptr_tag(v_value_1725_) == 0)
{
lean_object* v_toSignature_1726_; uint8_t v_recursive_1727_; lean_object* v_inlineAttr_x3f_1728_; lean_object* v_code_1729_; lean_object* v_name_1730_; lean_object* v_levelParams_1731_; lean_object* v_type_1732_; lean_object* v_params_1733_; uint8_t v_safe_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; uint8_t v___x_1737_; 
v_toSignature_1726_ = lean_ctor_get(v_decl_1700_, 0);
v_recursive_1727_ = lean_ctor_get_uint8(v_decl_1700_, sizeof(void*)*3);
v_inlineAttr_x3f_1728_ = lean_ctor_get(v_decl_1700_, 2);
v_code_1729_ = lean_ctor_get(v_value_1725_, 0);
v_name_1730_ = lean_ctor_get(v_toSignature_1726_, 0);
v_levelParams_1731_ = lean_ctor_get(v_toSignature_1726_, 1);
v_type_1732_ = lean_ctor_get(v_toSignature_1726_, 2);
v_params_1733_ = lean_ctor_get(v_toSignature_1726_, 3);
v_safe_1734_ = lean_ctor_get_uint8(v_toSignature_1726_, sizeof(void*)*4);
v___x_1735_ = lean_array_get_size(v_params_1733_);
v___x_1736_ = lean_unsigned_to_nat(0u);
v___x_1737_ = lean_nat_dec_eq(v___x_1735_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_object* v___y_1738_; uint8_t v___y_1739_; 
lean_inc_ref(v_decl_1700_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FindUsed_collectUsedParams(v_decl_1700_, v_a_1701_, v_a_1702_, v_a_1703_, v_a_1704_);
v___y_1738_ = _res.v0;
v___y_1739_ = _res.v1;
}
if (v___y_1739_ == 0)
{
lean_object* v_size_1740_; lean_object* v_buckets_1741_; uint8_t v___x_1742_; 
v_size_1740_ = lean_ctor_get(v___y_1738_, 0);
v_buckets_1741_ = lean_ctor_get(v___y_1738_, 1);
v___x_1742_ = lean_nat_dec_eq(v_size_1740_, v___x_1735_);
if (v___x_1742_ == 0)
{
lean_object* v_toCold_1743_; lean_object* v_options_1744_; lean_object* v_inheritedTraceOptions_1745_; uint8_t v_hasTrace_1746_; uint8_t v___x_1747_; lean_object* v___y_1749_; uint8_t v___y_1750_; lean_object* v___y_1751_; lean_object* v___y_1752_; size_t v___y_1753_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___y_1757_; uint8_t v___y_1758_; size_t v___y_1759_; lean_object* v___y_1760_; lean_object* v___y_1784_; uint8_t v___y_1785_; lean_object* v___y_1786_; lean_object* v___y_1787_; lean_object* v___y_1788_; size_t v___y_1789_; lean_object* v___y_1790_; lean_object* v___y_1791_; lean_object* v___y_1792_; uint8_t v___y_1793_; lean_object* v___y_1794_; size_t v___y_1795_; lean_object* v___y_1796_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; size_t v___y_1802_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1806_; uint8_t v___y_1807_; size_t v___y_1808_; lean_object* v___y_1809_; lean_object* v___y_1824_; lean_object* v___y_1825_; lean_object* v___y_1826_; lean_object* v___y_1827_; 
lean_inc_ref(v_params_1733_);
lean_inc_ref(v_type_1732_);
lean_inc(v_levelParams_1731_);
lean_inc(v_name_1730_);
lean_inc_ref(v_code_1729_);
lean_inc(v_inlineAttr_x3f_1728_);
lean_inc_ref(v_value_1725_);
lean_dec_ref(v_decl_1700_);
v_toCold_1743_ = lean_ctor_get(v_a_1703_, 0);
v_options_1744_ = lean_ctor_get(v_toCold_1743_, 2);
v_inheritedTraceOptions_1745_ = lean_ctor_get(v_toCold_1743_, 11);
v_hasTrace_1746_ = lean_ctor_get_uint8(v_options_1744_, sizeof(void*)*1);
v___x_1747_ = lean_nat_dec_eq(v_size_1740_, v___x_1736_);
if (v_hasTrace_1746_ == 0)
{
v___y_1824_ = v_a_1701_;
v___y_1825_ = v_a_1702_;
v___y_1826_ = v_a_1703_;
v___y_1827_ = v_a_1704_;
goto v___jp_1823_;
}
else
{
lean_object* v___x_1842_; lean_object* v___x_1843_; uint8_t v___x_1844_; 
v___x_1842_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__12));
v___x_1843_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__15, &l_Lean_Compiler_LCNF_Decl_reduceArity___closed__15_once, _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__15);
v___x_1844_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1745_, v_options_1744_, v___x_1843_);
if (v___x_1844_ == 0)
{
v___y_1824_ = v_a_1701_;
v___y_1825_ = v_a_1702_;
v___y_1826_ = v_a_1703_;
v___y_1827_ = v_a_1704_;
goto v___jp_1823_;
}
else
{
lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___y_1849_; lean_object* v___x_1858_; lean_object* v___x_1859_; uint8_t v___x_1860_; 
lean_inc(v_name_1730_);
v___x_1845_ = l_Lean_MessageData_ofName(v_name_1730_);
v___x_1846_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__17, &l_Lean_Compiler_LCNF_Decl_reduceArity___closed__17_once, _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__17);
v___x_1847_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1845_);
lean_ctor_set(v___x_1847_, 1, v___x_1846_);
v___x_1858_ = lean_box(0);
v___x_1859_ = lean_array_get_size(v_buckets_1741_);
v___x_1860_ = lean_nat_dec_lt(v___x_1736_, v___x_1859_);
if (v___x_1860_ == 0)
{
v___y_1849_ = v___x_1858_;
goto v___jp_1848_;
}
else
{
size_t v___x_1861_; size_t v___x_1862_; lean_object* v___x_1863_; 
v___x_1861_ = lean_usize_of_nat(v___x_1859_);
v___x_1862_ = ((size_t)0ULL);
v___x_1863_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__11(v_buckets_1741_, v___x_1861_, v___x_1862_, v___x_1858_);
v___y_1849_ = v___x_1863_;
goto v___jp_1848_;
}
v___jp_1848_:
{
lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___y_1855_; uint8_t v___y_1856_; 
v___x_1850_ = lean_box(0);
v___x_1851_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__7(v___y_1849_, v___x_1850_);
v___x_1852_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__8(v___x_1851_, v___x_1850_);
v___x_1853_ = l_Lean_MessageData_ofList(v___x_1852_);
v___x_1854_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1847_);
lean_ctor_set(v___x_1854_, 1, v___x_1853_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__9(v___x_1842_, v___x_1854_, v_a_1701_, v_a_1702_, v_a_1703_, v_a_1704_);
v___y_1855_ = _res.v0;
v___y_1856_ = _res.v1;
}
if (v___y_1856_ == 0)
{
lean_dec(v___y_1855_);
v___y_1824_ = v_a_1701_;
v___y_1825_ = v_a_1702_;
v___y_1826_ = v_a_1703_;
v___y_1827_ = v_a_1704_;
goto v___jp_1823_;
}
else
{
uint8_t v_tag_1857_; 
lean_dec(v___y_1738_);
lean_dec_ref(v_params_1733_);
lean_dec_ref(v_type_1732_);
lean_dec(v_levelParams_1731_);
lean_dec(v_name_1730_);
lean_dec_ref(v_code_1729_);
lean_dec(v_inlineAttr_x3f_1728_);
lean_dec_ref_known(v_value_1725_, 1);
v_tag_1857_ = 1;
struct lean_results_1 _res = {v___y_1855_, v_tag_1857_};
return _res;
}
}
}
}
v___jp_1748_:
{
if (lean_ptr_tag(v___y_1760_) == 0)
{
lean_object* v_a_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___y_1764_; uint8_t v___y_1765_; 
v_a_1761_ = lean_ctor_get(v___y_1760_, 0);
lean_inc(v_a_1761_);
lean_dec_ref_known(v___y_1760_, 1);
v___x_1762_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__1, &l_Lean_Compiler_LCNF_Decl_reduceArity___closed__1_once, _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__1);
v___x_1763_ = lean_st_mk_ref(v___x_1762_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__3(v___y_1753_, v___y_1759_, v_params_1733_, v___x_1742_, v___x_1763_, v___y_1751_, v___y_1756_, v___y_1754_, v___y_1752_);
v___y_1764_ = _res.v0;
v___y_1765_ = _res.v1;
}
if (v___y_1765_ == 0)
{
if (v___x_1747_ == 0)
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; size_t v_sz_1770_; lean_object* v___y_1771_; uint8_t v___y_1772_; 
v___x_1766_ = ((lean_object*)(l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__4));
v___x_1767_ = lean_array_get_size(v___y_1764_);
lean_inc(v___y_1764_);
v___x_1768_ = l_Array_toSubarray___redArg(v___y_1764_, v___x_1736_, v___x_1767_);
v___x_1769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1766_);
lean_ctor_set(v___x_1769_, 1, v___x_1768_);
v_sz_1770_ = lean_array_size(v___y_1757_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4___redArg(v___y_1757_, v_sz_1770_, v___y_1759_, v___x_1769_);
v___y_1771_ = _res.v0;
v___y_1772_ = _res.v1;
}
lean_dec_ref(v___y_1757_);
if (v___y_1772_ == 0)
{
lean_object* v_fst_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
v_fst_1773_ = lean_ctor_get(v___y_1771_, 0);
lean_inc(v_fst_1773_);
lean_dec(v___y_1771_);
v___x_1774_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1(v___y_1749_, v___y_1750_, v_name_1730_, v_levelParams_1731_, v_type_1732_, v___y_1764_, v_safe_1734_, v___x_1742_, v___x_1774_, v_fst_1773_, v___x_1742_, v___x_1763_, v___y_1751_, v___y_1756_, v___y_1754_, v___y_1752_);
v___x_1775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1775_, 0, _res.v0);
}
v___y_1707_ = v___x_1763_;
v___y_1708_ = v___y_1756_;
v___y_1709_ = v___y_1755_;
v___y_1710_ = v_a_1761_;
v___y_1711_ = v___y_1758_;
v___y_1712_ = v___x_1775_;
goto v___jp_1706_;
}
else
{
uint8_t v_tag_1776_; 
lean_dec(v___y_1764_);
lean_dec(v___x_1763_);
lean_dec(v_a_1761_);
lean_dec_ref(v___y_1755_);
lean_dec(v___y_1749_);
lean_dec_ref(v_type_1732_);
lean_dec(v_levelParams_1731_);
lean_dec(v_name_1730_);
v_tag_1776_ = 1;
struct lean_results_1 _res = {v___y_1771_, v_tag_1776_};
return _res;
}
}
else
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
lean_dec_ref(v___y_1757_);
v___x_1777_ = ((lean_object*)(l_Lean_Compiler_LCNF_ReduceArity_reduce___closed__5));
v___x_1778_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_reduceArity___lam__1(v___y_1749_, v___y_1750_, v_name_1730_, v_levelParams_1731_, v_type_1732_, v___y_1764_, v_safe_1734_, v___x_1742_, v___x_1778_, v___x_1777_, v___x_1742_, v___x_1763_, v___y_1751_, v___y_1756_, v___y_1754_, v___y_1752_);
v___x_1779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1779_, 0, _res.v0);
}
v___y_1707_ = v___x_1763_;
v___y_1708_ = v___y_1756_;
v___y_1709_ = v___y_1755_;
v___y_1710_ = v_a_1761_;
v___y_1711_ = v___y_1758_;
v___y_1712_ = v___x_1779_;
goto v___jp_1706_;
}
}
else
{
uint8_t v_tag_1780_; 
lean_dec(v___x_1763_);
lean_dec(v_a_1761_);
lean_dec_ref(v___y_1757_);
lean_dec_ref(v___y_1755_);
lean_dec(v___y_1749_);
lean_dec_ref(v_type_1732_);
lean_dec(v_levelParams_1731_);
lean_dec(v_name_1730_);
v_tag_1780_ = 1;
struct lean_results_1 _res = {v___y_1764_, v_tag_1780_};
return _res;
}
}
else
{
lean_object* v_a_1781_; uint8_t v_tag_1782_; 
lean_dec_ref(v___y_1757_);
lean_dec_ref(v___y_1755_);
lean_dec(v___y_1749_);
lean_dec_ref(v_params_1733_);
lean_dec_ref(v_type_1732_);
lean_dec(v_levelParams_1731_);
lean_dec(v_name_1730_);
v_a_1781_ = lean_ctor_get(v___y_1760_, 0);
lean_inc(v_a_1781_);
lean_dec_ref_known(v___y_1760_, 1);
v_tag_1782_ = 1;
struct lean_results_1 _res = {v_a_1781_, v_tag_1782_};
return _res;
}
}
v___jp_1783_:
{
lean_object* v___x_1797_; 
lean_inc(v___y_1787_);
lean_inc_ref(v___y_1790_);
lean_inc(v___y_1792_);
lean_inc_ref(v___y_1786_);
v___x_1797_ = lean_apply_6(v___y_1788_, v___y_1796_, v___y_1786_, v___y_1792_, v___y_1790_, v___y_1787_, lean_box(0));
v___y_1749_ = v___y_1784_;
v___y_1750_ = v___y_1785_;
v___y_1751_ = v___y_1786_;
v___y_1752_ = v___y_1787_;
v___y_1753_ = v___y_1789_;
v___y_1754_ = v___y_1790_;
v___y_1755_ = v___y_1791_;
v___y_1756_ = v___y_1792_;
v___y_1757_ = v___y_1794_;
v___y_1758_ = v___y_1793_;
v___y_1759_ = v___y_1795_;
v___y_1760_ = v___x_1797_;
goto v___jp_1748_;
}
v___jp_1798_:
{
if (v___x_1747_ == 0)
{
lean_object* v___x_1810_; uint8_t v___x_1811_; 
v___x_1810_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__2));
v___x_1811_ = lean_nat_dec_lt(v___x_1736_, v___x_1735_);
if (v___x_1811_ == 0)
{
lean_dec(v___y_1738_);
v___y_1784_ = v___y_1803_;
v___y_1785_ = v___y_1807_;
v___y_1786_ = v___y_1799_;
v___y_1787_ = v___y_1801_;
v___y_1788_ = v___y_1800_;
v___y_1789_ = v___y_1802_;
v___y_1790_ = v___y_1804_;
v___y_1791_ = v___y_1809_;
v___y_1792_ = v___y_1805_;
v___y_1793_ = v___y_1807_;
v___y_1794_ = v___y_1806_;
v___y_1795_ = v___y_1808_;
v___y_1796_ = v___x_1810_;
goto v___jp_1783_;
}
else
{
size_t v___x_1812_; lean_object* v___x_1813_; 
v___x_1812_ = lean_usize_of_nat(v___x_1735_);
v___x_1813_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__5(v___y_1738_, v_params_1733_, v___y_1808_, v___x_1812_, v___x_1810_);
lean_dec(v___y_1738_);
v___y_1784_ = v___y_1803_;
v___y_1785_ = v___y_1807_;
v___y_1786_ = v___y_1799_;
v___y_1787_ = v___y_1801_;
v___y_1788_ = v___y_1800_;
v___y_1789_ = v___y_1802_;
v___y_1790_ = v___y_1804_;
v___y_1791_ = v___y_1809_;
v___y_1792_ = v___y_1805_;
v___y_1793_ = v___y_1807_;
v___y_1794_ = v___y_1806_;
v___y_1795_ = v___y_1808_;
v___y_1796_ = v___x_1813_;
goto v___jp_1783_;
}
}
else
{
lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___y_1816_; uint8_t v___y_1817_; 
lean_dec(v___y_1738_);
v___x_1814_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__4));
v___x_1815_ = lean_obj_once(&l_Lean_Compiler_LCNF_Decl_reduceArity___closed__7, &l_Lean_Compiler_LCNF_Decl_reduceArity___closed__7_once, _init_l_Lean_Compiler_LCNF_Decl_reduceArity___closed__7);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkParam(v___y_1807_, v___x_1814_, v___x_1815_, v___x_1742_, v___y_1799_, v___y_1805_, v___y_1804_, v___y_1801_);
v___y_1816_ = _res.v0;
v___y_1817_ = _res.v1;
}
if (v___y_1817_ == 0)
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1818_ = lean_unsigned_to_nat(1u);
v___x_1819_ = lean_mk_empty_array_with_capacity(v___x_1818_);
v___x_1820_ = lean_array_push(v___x_1819_, v___y_1816_);
lean_inc(v___y_1801_);
lean_inc_ref(v___y_1804_);
lean_inc(v___y_1805_);
lean_inc_ref(v___y_1799_);
v___x_1821_ = lean_apply_6(v___y_1800_, v___x_1820_, v___y_1799_, v___y_1805_, v___y_1804_, v___y_1801_, lean_box(0));
v___y_1749_ = v___y_1803_;
v___y_1750_ = v___y_1807_;
v___y_1751_ = v___y_1799_;
v___y_1752_ = v___y_1801_;
v___y_1753_ = v___y_1802_;
v___y_1754_ = v___y_1804_;
v___y_1755_ = v___y_1809_;
v___y_1756_ = v___y_1805_;
v___y_1757_ = v___y_1806_;
v___y_1758_ = v___y_1807_;
v___y_1759_ = v___y_1808_;
v___y_1760_ = v___x_1821_;
goto v___jp_1748_;
}
else
{
uint8_t v_tag_1822_; 
lean_dec_ref(v___y_1809_);
lean_dec_ref(v___y_1806_);
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1800_);
lean_dec_ref(v_params_1733_);
lean_dec_ref(v_type_1732_);
lean_dec(v_levelParams_1731_);
lean_dec(v_name_1730_);
v_tag_1822_ = 1;
struct lean_results_1 _res = {v___y_1816_, v_tag_1822_};
return _res;
}
}
}
v___jp_1823_:
{
size_t v_sz_1828_; size_t v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___f_1836_; uint8_t v___x_1837_; lean_object* v___x_1838_; uint8_t v___x_1839_; 
v_sz_1828_ = lean_array_size(v_params_1733_);
v___x_1829_ = ((size_t)0ULL);
lean_inc_ref(v_params_1733_);
v___x_1830_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__1(v___y_1738_, v_sz_1828_, v___x_1829_, v_params_1733_);
v___x_1831_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__9));
lean_inc_n(v_name_1730_, 2);
v___x_1832_ = l_Lean_Name_append(v_name_1730_, v___x_1831_);
v___x_1833_ = lean_box(v___x_1747_);
v___x_1834_ = lean_box(v_safe_1734_);
v___x_1835_ = lean_box(v_recursive_1727_);
lean_inc_ref(v___x_1830_);
lean_inc(v___x_1832_);
v___f_1836_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Decl_reduceArity___lam__0___boxed), 15, 9);
lean_closure_set(v___f_1836_, 0, v_name_1730_);
lean_closure_set(v___f_1836_, 1, v___x_1832_);
lean_closure_set(v___f_1836_, 2, v___x_1830_);
lean_closure_set(v___f_1836_, 3, v___x_1833_);
lean_closure_set(v___f_1836_, 4, v_value_1725_);
lean_closure_set(v___f_1836_, 5, v_code_1729_);
lean_closure_set(v___f_1836_, 6, v___x_1834_);
lean_closure_set(v___f_1836_, 7, v___x_1835_);
lean_closure_set(v___f_1836_, 8, v_inlineAttr_x3f_1728_);
v___x_1837_ = 0;
v___x_1838_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__2));
v___x_1839_ = lean_nat_dec_lt(v___x_1736_, v___x_1735_);
if (v___x_1839_ == 0)
{
v___y_1799_ = v___y_1824_;
v___y_1800_ = v___f_1836_;
v___y_1801_ = v___y_1827_;
v___y_1802_ = v_sz_1828_;
v___y_1803_ = v___x_1832_;
v___y_1804_ = v___y_1826_;
v___y_1805_ = v___y_1825_;
v___y_1806_ = v___x_1830_;
v___y_1807_ = v___x_1837_;
v___y_1808_ = v___x_1829_;
v___y_1809_ = v___x_1838_;
goto v___jp_1798_;
}
else
{
size_t v___x_1840_; lean_object* v___x_1841_; 
v___x_1840_ = lean_usize_of_nat(v___x_1735_);
v___x_1841_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__6(v___y_1738_, v_params_1733_, v___x_1829_, v___x_1840_, v___x_1838_);
v___y_1799_ = v___y_1824_;
v___y_1800_ = v___f_1836_;
v___y_1801_ = v___y_1827_;
v___y_1802_ = v_sz_1828_;
v___y_1803_ = v___x_1832_;
v___y_1804_ = v___y_1826_;
v___y_1805_ = v___y_1825_;
v___y_1806_ = v___x_1830_;
v___y_1807_ = v___x_1837_;
v___y_1808_ = v___x_1829_;
v___y_1809_ = v___x_1841_;
goto v___jp_1798_;
}
}
}
else
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; uint8_t v_tag_1867_; 
lean_dec(v___y_1738_);
v___x_1864_ = lean_unsigned_to_nat(1u);
v___x_1865_ = lean_mk_empty_array_with_capacity(v___x_1864_);
v___x_1866_ = lean_array_push(v___x_1865_, v_decl_1700_);
v_tag_1867_ = 0;
struct lean_results_1 _res = {v___x_1866_, v_tag_1867_};
return _res;
}
}
else
{
uint8_t v_tag_1868_; 
lean_dec_ref(v_decl_1700_);
v_tag_1868_ = 1;
struct lean_results_1 _res = {v___y_1738_, v_tag_1868_};
return _res;
}
}
else
{
lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; uint8_t v_tag_1872_; 
v___x_1869_ = lean_unsigned_to_nat(1u);
v___x_1870_ = lean_mk_empty_array_with_capacity(v___x_1869_);
v___x_1871_ = lean_array_push(v___x_1870_, v_decl_1700_);
v_tag_1872_ = 0;
struct lean_results_1 _res = {v___x_1871_, v_tag_1872_};
return _res;
}
}
else
{
lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; uint8_t v_tag_1876_; 
v___x_1873_ = lean_unsigned_to_nat(1u);
v___x_1874_ = lean_mk_empty_array_with_capacity(v___x_1873_);
v___x_1875_ = lean_array_push(v___x_1874_, v_decl_1700_);
v_tag_1876_ = 0;
struct lean_results_1 _res = {v___x_1875_, v_tag_1876_};
return _res;
}
v___jp_1706_:
{
if (lean_ptr_tag(v___y_1712_) == 0)
{
lean_object* v_a_1713_; lean_object* v___x_1714_; lean_object* v___y_1715_; uint8_t v___y_1716_; 
v_a_1713_ = lean_ctor_get(v___y_1712_, 0);
lean_inc(v_a_1713_);
lean_dec_ref_known(v___y_1712_, 1);
v___x_1714_ = lean_st_ref_get(v___y_1707_);
lean_dec(v___y_1707_);
lean_dec(v___x_1714_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParams___redArg(v___y_1711_, v___y_1709_, v___y_1708_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
lean_dec_ref(v___y_1709_);
if (v___y_1716_ == 0)
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; uint8_t v_tag_1721_; 
lean_dec(v___y_1715_);
v___x_1717_ = lean_unsigned_to_nat(2u);
v___x_1718_ = lean_mk_empty_array_with_capacity(v___x_1717_);
v___x_1719_ = lean_array_push(v___x_1718_, v___y_1710_);
v___x_1720_ = lean_array_push(v___x_1719_, v_a_1713_);
v_tag_1721_ = 0;
struct lean_results_1 _res = {v___x_1720_, v_tag_1721_};
return _res;
}
else
{
uint8_t v_tag_1722_; 
lean_dec(v_a_1713_);
lean_dec_ref(v___y_1710_);
v_tag_1722_ = 1;
struct lean_results_1 _res = {v___y_1715_, v_tag_1722_};
return _res;
}
}
else
{
lean_object* v_a_1723_; uint8_t v_tag_1724_; 
lean_dec_ref(v___y_1710_);
lean_dec_ref(v___y_1709_);
lean_dec(v___y_1707_);
v_a_1723_ = lean_ctor_get(v___y_1712_, 0);
lean_inc(v_a_1723_);
lean_dec_ref_known(v___y_1712_, 1);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v_a_1723_, v_tag_1724_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_reduceArity___boxed(lean_object* v_decl_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_){
_start:
{
lean_object* v_res_1883_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_reduceArity(v_decl_1877_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_);
v_res_1883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1883_, 0, _res.v0);
}
lean_dec(v_a_1881_);
lean_dec_ref(v_a_1880_);
lean_dec(v_a_1879_);
lean_dec_ref(v_a_1878_);
return v_res_1883_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0(lean_object* v_00_u03b2_1884_, lean_object* v_m_1885_, lean_object* v_a_1886_){
_start:
{
uint8_t v___x_1887_; 
v___x_1887_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___redArg(v_m_1885_, v_a_1886_);
return v___x_1887_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0___boxed(lean_object* v_00_u03b2_1888_, lean_object* v_m_1889_, lean_object* v_a_1890_){
_start:
{
uint8_t v_res_1891_; lean_object* v_r_1892_; 
v_res_1891_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__0(v_00_u03b2_1888_, v_m_1889_, v_a_1890_);
lean_dec(v_a_1890_);
lean_dec_ref(v_m_1889_);
v_r_1892_ = lean_box(v_res_1891_);
return v_r_1892_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4(lean_object* v_as_1893_, size_t v_sz_1894_, size_t v_i_1895_, lean_object* v_b_1896_, uint8_t v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4___redArg(v_as_1893_, v_sz_1894_, v_i_1895_, v_b_1896_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4___boxed(lean_object* v_as_1906_, lean_object* v_sz_1907_, lean_object* v_i_1908_, lean_object* v_b_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_){
_start:
{
size_t v_sz_boxed_1917_; size_t v_i_boxed_1918_; uint8_t v___y_10694__boxed_1919_; lean_object* v_res_1920_; 
v_sz_boxed_1917_ = lean_unbox_usize(v_sz_1907_);
lean_dec(v_sz_1907_);
v_i_boxed_1918_ = lean_unbox_usize(v_i_1908_);
lean_dec(v_i_1908_);
v___y_10694__boxed_1919_ = lean_unbox(v___y_1910_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Decl_reduceArity_spec__4(v_as_1906_, v_sz_boxed_1917_, v_i_boxed_1918_, v_b_1909_, v___y_10694__boxed_1919_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
v_res_1920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1920_, 0, _res.v0);
}
lean_dec(v___y_1915_);
lean_dec_ref(v___y_1914_);
lean_dec(v___y_1913_);
lean_dec_ref(v___y_1912_);
lean_dec(v___y_1911_);
lean_dec_ref(v_as_1906_);
return v_res_1920_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_reduceArity_spec__0(lean_object* v_as_1921_, size_t v_i_1922_, size_t v_stop_1923_, lean_object* v_b_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_){
_start:
{
uint8_t v___x_1930_; 
v___x_1930_ = lean_usize_dec_eq(v_i_1922_, v_stop_1923_);
if (v___x_1930_ == 0)
{
lean_object* v___x_1931_; lean_object* v___y_1932_; uint8_t v___y_1933_; 
v___x_1931_ = lean_array_uget_borrowed(v_as_1921_, v_i_1922_);
lean_inc(v___x_1931_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_reduceArity(v___x_1931_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
v___y_1932_ = _res.v0;
v___y_1933_ = _res.v1;
}
if (v___y_1933_ == 0)
{
lean_object* v___x_1934_; size_t v___x_1935_; size_t v___x_1936_; 
v___x_1934_ = l_Array_append___redArg(v_b_1924_, v___y_1932_);
lean_dec(v___y_1932_);
v___x_1935_ = ((size_t)1ULL);
v___x_1936_ = lean_usize_add(v_i_1922_, v___x_1935_);
v_i_1922_ = v___x_1936_;
v_b_1924_ = v___x_1934_;
goto _start;
}
else
{
lean_dec_ref(v_b_1924_);
struct lean_results_1 _res = {v___y_1932_, v___y_1933_};
return _res;
}
}
else
{
uint8_t v_tag_1939_; 
v_tag_1939_ = 0;
struct lean_results_1 _res = {v_b_1924_, v_tag_1939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_reduceArity_spec__0___boxed(lean_object* v_as_1940_, lean_object* v_i_1941_, lean_object* v_stop_1942_, lean_object* v_b_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_){
_start:
{
size_t v_i_boxed_1949_; size_t v_stop_boxed_1950_; lean_object* v_res_1951_; 
v_i_boxed_1949_ = lean_unbox_usize(v_i_1941_);
lean_dec(v_i_1941_);
v_stop_boxed_1950_ = lean_unbox_usize(v_stop_1942_);
lean_dec(v_stop_1942_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_reduceArity_spec__0(v_as_1940_, v_i_boxed_1949_, v_stop_boxed_1950_, v_b_1943_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_);
v_res_1951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1951_, 0, _res.v0);
}
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec(v___y_1945_);
lean_dec_ref(v___y_1944_);
lean_dec_ref(v_as_1940_);
return v_res_1951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_reduceArity___lam__0(lean_object* v___x_1952_, lean_object* v_decls_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; uint8_t v___x_1961_; 
v___x_1959_ = lean_mk_empty_array_with_capacity(v___x_1952_);
v___x_1960_ = lean_array_get_size(v_decls_1953_);
v___x_1961_ = lean_nat_dec_lt(v___x_1952_, v___x_1960_);
if (v___x_1961_ == 0)
{
uint8_t v_tag_1962_; 
v_tag_1962_ = 0;
struct lean_results_1 _res = {v___x_1959_, v_tag_1962_};
return _res;
}
else
{
size_t v___x_1963_; size_t v___x_1964_; 
v___x_1963_ = ((size_t)0ULL);
v___x_1964_ = lean_usize_of_nat(v___x_1960_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_reduceArity_spec__0(v_decls_1953_, v___x_1963_, v___x_1964_, v___x_1959_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_reduceArity___lam__0___boxed(lean_object* v___x_1967_, lean_object* v_decls_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
lean_object* v_res_1974_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_reduceArity___lam__0(v___x_1967_, v_decls_1968_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_);
v_res_1974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1974_, 0, _res.v0);
}
lean_dec(v___y_1972_);
lean_dec_ref(v___y_1971_);
lean_dec(v___y_1970_);
lean_dec_ref(v___y_1969_);
lean_dec_ref(v_decls_1968_);
lean_dec(v___x_1967_);
return v_res_1974_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2037_ = lean_unsigned_to_nat(2803462840u);
v___x_2038_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_));
v___x_2039_ = l_Lean_Name_num___override(v___x_2038_, v___x_2037_);
return v___x_2039_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; 
v___x_2041_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_));
v___x_2042_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_);
v___x_2043_ = l_Lean_Name_str___override(v___x_2042_, v___x_2041_);
return v___x_2043_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; 
v___x_2045_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_));
v___x_2046_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_);
v___x_2047_ = l_Lean_Name_str___override(v___x_2046_, v___x_2045_);
return v___x_2047_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; 
v___x_2048_ = lean_unsigned_to_nat(2u);
v___x_2049_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_);
v___x_2050_ = l_Lean_Name_num___override(v___x_2049_, v___x_2048_);
return v___x_2050_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2052_; uint8_t v___x_2053_; lean_object* v___x_2054_; 
v___x_2052_ = ((lean_object*)(l_Lean_Compiler_LCNF_Decl_reduceArity___closed__12));
v___x_2053_ = 1;
v___x_2054_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_2052_, v___x_2053_, v___x_2054_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2____boxed(lean_object* v_a_2057_){
_start:
{
lean_object* v_res_2058_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2_();
v_res_2058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2058_, 0, _res.v0);
}
return v_res_2058_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ReduceArity(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_ReduceArity_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_ReduceArity_2803462840____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ReduceArity(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ReduceArity(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ReduceArity(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ReduceArity(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ReduceArity(builtin);
}
#ifdef __cplusplus
}
#endif
