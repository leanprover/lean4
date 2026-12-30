// Lean compiler output
// Module: Lean.Elab.Tactic.Grind.RawRefine
// Imports: public import Lean.Elab.Tactic.Grind.Basic import Lean.Elab.RawTerm import Lean.Meta.Sym.Util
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
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_preprocessExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Expr_checkMaxShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_MVarId_checkMaxShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_RawTerm_rawStxParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_liftSymM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Grind_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_RawTerm_runTacHoles(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_Sym_sym_debug;
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8(uint8_t, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 19, .m_data = "refine raw⟦⟧ local "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " (value)"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 45, .m_data = "refine raw⟦⟧ hole: the local context has gaps"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 17, .m_data = "refine raw⟦⟧ hole"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "type mismatch: the raw term has type"};
static const lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "\nbut the goal is"};
static const lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Grind_refineRawTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(lean_object* v_mvarId_1_, lean_object* v_x_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___y_8_; uint8_t v___y_9_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1_, v_x_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
uint8_t v_tag_10_; 
v_tag_10_ = 0;
struct lean_results_1 _res = {v___y_8_, v_tag_10_};
return _res;
}
else
{
uint8_t v_tag_11_; 
v_tag_11_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg___boxed(lean_object* v_mvarId_12_, lean_object* v_x_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(v_mvarId_12_, v_x_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0(lean_object* v_00_u03b1_20_, lean_object* v_mvarId_21_, lean_object* v_x_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(v_mvarId_21_, v_x_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___boxed(lean_object* v_00_u03b1_30_, lean_object* v_mvarId_31_, lean_object* v_x_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0(v_00_u03b1_30_, v_mvarId_31_, v_x_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
return v_res_38_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3(lean_object* v_opts_39_, lean_object* v_opt_40_){
_start:
{
lean_object* v_name_41_; lean_object* v_defValue_42_; lean_object* v_map_43_; lean_object* v___x_44_; 
v_name_41_ = lean_ctor_get(v_opt_40_, 0);
v_defValue_42_ = lean_ctor_get(v_opt_40_, 1);
v_map_43_ = lean_ctor_get(v_opts_39_, 0);
v___x_44_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_43_, v_name_41_);
if (!lean_is_scalar(v___x_44_))
{
lean_object* v_val_46_; 
v_val_46_ = lean_ctor_get(v___x_44_, 0);
lean_inc(v_val_46_);
lean_dec_ref_known(v___x_44_, 1);
if (lean_obj_tag(v_val_46_) == 1)
{
uint8_t v_v_47_; 
v_v_47_ = lean_ctor_get_uint8(v_val_46_, 0);
lean_dec_ref_known(v_val_46_, 0);
return v_v_47_;
}
else
{
uint8_t v___x_48_; 
lean_dec(v_val_46_);
v___x_48_ = lean_unbox(v_defValue_42_);
return v___x_48_;
}
}
else
{
uint8_t v___x_45_; 
v___x_45_ = lean_unbox(v_defValue_42_);
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3___boxed(lean_object* v_opts_49_, lean_object* v_opt_50_){
_start:
{
uint8_t v_res_51_; lean_object* v_r_52_; 
v_res_51_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3(v_opts_49_, v_opt_50_);
lean_dec_ref(v_opt_50_);
lean_dec_ref(v_opts_49_);
v_r_52_ = lean_box(v_res_51_);
return v_r_52_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0(lean_object* v_x_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v___x_61_; 
lean_inc(v___y_55_);
lean_inc_ref(v___y_54_);
v___x_61_ = lean_apply_7(v_x_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_61_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_61_);
lean_dec_ref(v___x_61_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0___boxed(lean_object* v_x_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0(v_x_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_64_);
lean_dec_ref(v___y_63_);
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(lean_object* v_mvarId_71_, lean_object* v_x_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_){
_start:
{
lean_object* v___f_80_; lean_object* v___y_81_; uint8_t v___y_82_; 
lean_inc(v___y_74_);
lean_inc_ref(v___y_73_);
v___f_80_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_80_, 0, v_x_72_);
lean_closure_set(v___f_80_, 1, v___y_73_);
lean_closure_set(v___f_80_, 2, v___y_74_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_71_, v___f_80_, v___y_75_, v___y_76_, v___y_77_, v___y_78_);
v___y_81_ = _res.v0;
v___y_82_ = _res.v1;
}
if (v___y_82_ == 0)
{
struct lean_results_1 _res = {v___y_81_, v___y_82_};
return _res;
}
else
{
uint8_t v_tag_83_; 
v_tag_83_ = 1;
struct lean_results_1 _res = {v___y_81_, v_tag_83_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___boxed(lean_object* v_mvarId_84_, lean_object* v_x_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(v_mvarId_84_, v_x_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7(lean_object* v_00_u03b1_94_, lean_object* v_mvarId_95_, lean_object* v_x_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(v_mvarId_95_, v_x_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___boxed(lean_object* v_00_u03b1_106_, lean_object* v_mvarId_107_, lean_object* v_x_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v_res_116_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7(v_00_u03b1_106_, v_mvarId_107_, v_x_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_);
v_res_116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_116_, 0, _res.v0);
}
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
return v_res_116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0(lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v_e_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_){
_start:
{
return l_Lean_Meta_Sym_preprocessExpr(v_e_119_, v___y_117_, v___y_118_, v___y_120_, v___y_121_, v___y_122_, v___y_123_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0___boxed(lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v_e_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_){
_start:
{
lean_object* v_res_135_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0(v___y_127_, v___y_128_, v_e_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_);
v_res_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_135_, 0, _res.v0);
}
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1(lean_object* v_a_136_, lean_object* v_a_137_, uint8_t v_transparency_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
lean_object* v___y_147_; lean_object* v_mvarId_152_; lean_object* v___x_153_; uint8_t v_transparency_154_; lean_object* v___f_155_; lean_object* v___x_156_; uint8_t v___x_157_; 
v_mvarId_152_ = lean_ctor_get(v_a_136_, 1);
lean_inc(v_mvarId_152_);
lean_dec_ref(v_a_136_);
v___x_153_ = l_Lean_Meta_Context_config(v___y_141_);
v_transparency_154_ = lean_ctor_get_uint8(v___x_153_, 9);
lean_dec_ref(v___x_153_);
lean_inc(v___y_140_);
lean_inc_ref(v___y_139_);
v___f_155_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0___boxed), 8, 2);
lean_closure_set(v___f_155_, 0, v___y_139_);
lean_closure_set(v___f_155_, 1, v___y_140_);
v___x_156_ = lean_apply_1(v_a_137_, v___f_155_);
v___x_157_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_154_, v_transparency_138_);
if (v___x_157_ == 0)
{
lean_object* v_keyedConfig_158_; uint8_t v_trackZetaDelta_159_; lean_object* v_zetaDeltaSet_160_; lean_object* v_lctx_161_; lean_object* v_localInstances_162_; lean_object* v_defEqCtx_x3f_163_; lean_object* v_synthPendingDepth_164_; lean_object* v_customCanUnfoldPredicate_x3f_165_; uint8_t v_univApprox_166_; uint8_t v_inTypeClassResolution_167_; uint8_t v_cacheInferType_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v_keyedConfig_158_ = lean_ctor_get(v___y_141_, 0);
v_trackZetaDelta_159_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*7);
v_zetaDeltaSet_160_ = lean_ctor_get(v___y_141_, 1);
v_lctx_161_ = lean_ctor_get(v___y_141_, 2);
v_localInstances_162_ = lean_ctor_get(v___y_141_, 3);
v_defEqCtx_x3f_163_ = lean_ctor_get(v___y_141_, 4);
v_synthPendingDepth_164_ = lean_ctor_get(v___y_141_, 5);
v_customCanUnfoldPredicate_x3f_165_ = lean_ctor_get(v___y_141_, 6);
v_univApprox_166_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_167_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*7 + 2);
v_cacheInferType_168_ = lean_ctor_get_uint8(v___y_141_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_158_);
v___x_169_ = l_Lean_Meta_ConfigWithKey_setTransparency(v_transparency_138_, v_keyedConfig_158_);
lean_inc(v_customCanUnfoldPredicate_x3f_165_);
lean_inc(v_synthPendingDepth_164_);
lean_inc(v_defEqCtx_x3f_163_);
lean_inc_ref(v_localInstances_162_);
lean_inc_ref(v_lctx_161_);
lean_inc(v_zetaDeltaSet_160_);
v___x_170_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_170_, 0, v___x_169_);
lean_ctor_set(v___x_170_, 1, v_zetaDeltaSet_160_);
lean_ctor_set(v___x_170_, 2, v_lctx_161_);
lean_ctor_set(v___x_170_, 3, v_localInstances_162_);
lean_ctor_set(v___x_170_, 4, v_defEqCtx_x3f_163_);
lean_ctor_set(v___x_170_, 5, v_synthPendingDepth_164_);
lean_ctor_set(v___x_170_, 6, v_customCanUnfoldPredicate_x3f_165_);
lean_ctor_set_uint8(v___x_170_, sizeof(void*)*7, v_trackZetaDelta_159_);
lean_ctor_set_uint8(v___x_170_, sizeof(void*)*7 + 1, v_univApprox_166_);
lean_ctor_set_uint8(v___x_170_, sizeof(void*)*7 + 2, v_inTypeClassResolution_167_);
lean_ctor_set_uint8(v___x_170_, sizeof(void*)*7 + 3, v_cacheInferType_168_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(v_mvarId_152_, v___x_156_, v___x_170_, v___y_142_, v___y_143_, v___y_144_);
v___x_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_171_, 0, _res.v0);
}
lean_dec_ref_known(v___x_170_, 7);
v___y_147_ = v___x_171_;
goto v___jp_146_;
}
else
{
lean_object* v___x_172_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(v_mvarId_152_, v___x_156_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___x_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_172_, 0, _res.v0);
}
v___y_147_ = v___x_172_;
goto v___jp_146_;
}
v___jp_146_:
{
if (lean_ptr_tag(v___y_147_) == 0)
{
lean_object* v_a_148_; uint8_t v_tag_149_; 
v_a_148_ = lean_ctor_get(v___y_147_, 0);
lean_inc(v_a_148_);
lean_dec_ref_known(v___y_147_, 1);
v_tag_149_ = 0;
struct lean_results_1 _res = {v_a_148_, v_tag_149_};
return _res;
}
else
{
lean_object* v_a_150_; uint8_t v_tag_151_; 
v_a_150_ = lean_ctor_get(v___y_147_, 0);
lean_inc(v_a_150_);
lean_dec_ref_known(v___y_147_, 1);
v_tag_151_ = 1;
struct lean_results_1 _res = {v_a_150_, v_tag_151_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1___boxed(lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_transparency_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
uint8_t v_transparency_boxed_183_; lean_object* v_res_184_; 
v_transparency_boxed_183_ = lean_unbox(v_transparency_175_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1(v_a_173_, v_a_174_, v_transparency_boxed_183_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
v_res_184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_184_, 0, _res.v0);
}
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
return v_res_184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(lean_object* v_msgData_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
lean_object* v___x_191_; lean_object* v_env_192_; uint8_t v___x_193_; lean_object* v_env_194_; lean_object* v___x_195_; lean_object* v_toCold_196_; lean_object* v_mctx_197_; lean_object* v_lctx_198_; lean_object* v_options_199_; lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v_tag_202_; 
v___x_191_ = lean_st_ref_get(v___y_189_);
v_env_192_ = lean_ctor_get(v___x_191_, 0);
lean_inc_ref(v_env_192_);
lean_dec(v___x_191_);
v___x_193_ = 0;
v_env_194_ = l_Lean_Environment_setRecordingDeps(v_env_192_, v___x_193_);
v___x_195_ = lean_st_ref_get(v___y_187_);
v_toCold_196_ = lean_ctor_get(v___y_188_, 0);
v_mctx_197_ = lean_ctor_get(v___x_195_, 0);
lean_inc_ref(v_mctx_197_);
lean_dec(v___x_195_);
v_lctx_198_ = lean_ctor_get(v___y_186_, 2);
v_options_199_ = lean_ctor_get(v_toCold_196_, 2);
lean_inc_ref(v_options_199_);
lean_inc_ref(v_lctx_198_);
v___x_200_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_200_, 0, v_env_194_);
lean_ctor_set(v___x_200_, 1, v_mctx_197_);
lean_ctor_set(v___x_200_, 2, v_lctx_198_);
lean_ctor_set(v___x_200_, 3, v_options_199_);
v___x_201_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_200_);
lean_ctor_set(v___x_201_, 1, v_msgData_185_);
v_tag_202_ = 0;
struct lean_results_1 _res = {v___x_201_, v_tag_202_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11___boxed(lean_object* v_msgData_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
lean_object* v_res_209_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(v_msgData_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_);
v_res_209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_209_, 0, _res.v0);
}
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
return v_res_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(lean_object* v_msg_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v_ref_216_; lean_object* v___y_217_; uint8_t v___y_218_; lean_object* v___x_219_; uint8_t v_tag_220_; 
v_ref_216_ = lean_ctor_get(v___y_213_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(v_msg_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
lean_inc(v_ref_216_);
v___x_219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_219_, 0, v_ref_216_);
lean_ctor_set(v___x_219_, 1, v___y_217_);
v_tag_220_ = 1;
struct lean_results_1 _res = {v___x_219_, v_tag_220_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg___boxed(lean_object* v_msg_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_res_227_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(v_msg_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_);
v_res_227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_227_, 0, _res.v0);
}
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
return v_res_227_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9(uint8_t v___x_228_, lean_object* v_as_229_, size_t v_i_230_, size_t v_stop_231_){
_start:
{
uint8_t v___x_236_; 
v___x_236_ = lean_usize_dec_eq(v_i_230_, v_stop_231_);
if (v___x_236_ == 0)
{
lean_object* v___x_237_; 
v___x_237_ = lean_array_uget_borrowed(v_as_229_, v_i_230_);
if (!lean_is_scalar(v___x_237_))
{
goto v___jp_232_;
}
else
{
if (v___x_228_ == 0)
{
goto v___jp_232_;
}
else
{
return v___x_228_;
}
}
}
else
{
uint8_t v___x_238_; 
v___x_238_ = 0;
return v___x_238_;
}
v___jp_232_:
{
size_t v___x_233_; size_t v___x_234_; 
v___x_233_ = ((size_t)1ULL);
v___x_234_ = lean_usize_add(v_i_230_, v___x_233_);
v_i_230_ = v___x_234_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9___boxed(lean_object* v___x_239_, lean_object* v_as_240_, lean_object* v_i_241_, lean_object* v_stop_242_){
_start:
{
uint8_t v___x_19524__boxed_243_; size_t v_i_boxed_244_; size_t v_stop_boxed_245_; uint8_t v_res_246_; lean_object* v_r_247_; 
v___x_19524__boxed_243_ = lean_unbox(v___x_239_);
v_i_boxed_244_ = lean_unbox_usize(v_i_241_);
lean_dec(v_i_241_);
v_stop_boxed_245_ = lean_unbox_usize(v_stop_242_);
lean_dec(v_stop_242_);
v_res_246_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9(v___x_19524__boxed_243_, v_as_240_, v_i_boxed_244_, v_stop_boxed_245_);
lean_dec_ref(v_as_240_);
v_r_247_ = lean_box(v_res_246_);
return v_r_247_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8(uint8_t v___x_248_, lean_object* v_x_249_){
_start:
{
if (lean_ptr_tag(v_x_249_) == 0)
{
lean_object* v_cs_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v_cs_250_ = lean_ctor_get(v_x_249_, 0);
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = lean_array_get_size(v_cs_250_);
v___x_253_ = lean_nat_dec_lt(v___x_251_, v___x_252_);
if (v___x_253_ == 0)
{
return v___x_253_;
}
else
{
size_t v___x_254_; size_t v___x_255_; uint8_t v___x_256_; 
v___x_254_ = ((size_t)0ULL);
v___x_255_ = lean_usize_of_nat(v___x_252_);
v___x_256_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14(v___x_248_, v_cs_250_, v___x_254_, v___x_255_);
return v___x_256_;
}
}
else
{
lean_object* v_vs_257_; lean_object* v___x_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v_vs_257_ = lean_ctor_get(v_x_249_, 0);
v___x_258_ = lean_unsigned_to_nat(0u);
v___x_259_ = lean_array_get_size(v_vs_257_);
v___x_260_ = lean_nat_dec_lt(v___x_258_, v___x_259_);
if (v___x_260_ == 0)
{
return v___x_260_;
}
else
{
size_t v___x_261_; size_t v___x_262_; uint8_t v___x_263_; 
v___x_261_ = ((size_t)0ULL);
v___x_262_ = lean_usize_of_nat(v___x_259_);
v___x_263_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9(v___x_248_, v_vs_257_, v___x_261_, v___x_262_);
return v___x_263_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14(uint8_t v___x_264_, lean_object* v_as_265_, size_t v_i_266_, size_t v_stop_267_){
_start:
{
uint8_t v___x_268_; 
v___x_268_ = lean_usize_dec_eq(v_i_266_, v_stop_267_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; uint8_t v___x_270_; 
v___x_269_ = lean_array_uget_borrowed(v_as_265_, v_i_266_);
v___x_270_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8(v___x_264_, v___x_269_);
if (v___x_270_ == 0)
{
size_t v___x_271_; size_t v___x_272_; 
v___x_271_ = ((size_t)1ULL);
v___x_272_ = lean_usize_add(v_i_266_, v___x_271_);
v_i_266_ = v___x_272_;
goto _start;
}
else
{
return v___x_270_;
}
}
else
{
uint8_t v___x_274_; 
v___x_274_ = 0;
return v___x_274_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14___boxed(lean_object* v___x_275_, lean_object* v_as_276_, lean_object* v_i_277_, lean_object* v_stop_278_){
_start:
{
uint8_t v___x_19542__boxed_279_; size_t v_i_boxed_280_; size_t v_stop_boxed_281_; uint8_t v_res_282_; lean_object* v_r_283_; 
v___x_19542__boxed_279_ = lean_unbox(v___x_275_);
v_i_boxed_280_ = lean_unbox_usize(v_i_277_);
lean_dec(v_i_277_);
v_stop_boxed_281_ = lean_unbox_usize(v_stop_278_);
lean_dec(v_stop_278_);
v_res_282_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14(v___x_19542__boxed_279_, v_as_276_, v_i_boxed_280_, v_stop_boxed_281_);
lean_dec_ref(v_as_276_);
v_r_283_ = lean_box(v_res_282_);
return v_r_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8___boxed(lean_object* v___x_284_, lean_object* v_x_285_){
_start:
{
uint8_t v___x_19550__boxed_286_; uint8_t v_res_287_; lean_object* v_r_288_; 
v___x_19550__boxed_286_ = lean_unbox(v___x_284_);
v_res_287_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8(v___x_19550__boxed_286_, v_x_285_);
lean_dec_ref(v_x_285_);
v_r_288_ = lean_box(v_res_287_);
return v_r_288_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5(uint8_t v___x_289_, lean_object* v_t_290_){
_start:
{
lean_object* v_root_291_; lean_object* v_tail_292_; uint8_t v___x_293_; 
v_root_291_ = lean_ctor_get(v_t_290_, 0);
v_tail_292_ = lean_ctor_get(v_t_290_, 1);
v___x_293_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8(v___x_289_, v_root_291_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_294_ = lean_unsigned_to_nat(0u);
v___x_295_ = lean_array_get_size(v_tail_292_);
v___x_296_ = lean_nat_dec_lt(v___x_294_, v___x_295_);
if (v___x_296_ == 0)
{
return v___x_296_;
}
else
{
size_t v___x_297_; size_t v___x_298_; uint8_t v___x_299_; 
v___x_297_ = ((size_t)0ULL);
v___x_298_ = lean_usize_of_nat(v___x_295_);
v___x_299_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9(v___x_289_, v_tail_292_, v___x_297_, v___x_298_);
return v___x_299_;
}
}
else
{
return v___x_293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5___boxed(lean_object* v___x_300_, lean_object* v_t_301_){
_start:
{
uint8_t v___x_19593__boxed_302_; uint8_t v_res_303_; lean_object* v_r_304_; 
v___x_19593__boxed_302_ = lean_unbox(v___x_300_);
v_res_303_ = l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5(v___x_19593__boxed_302_, v_t_301_);
lean_dec_ref(v_t_301_);
v_r_304_ = lean_box(v_res_303_);
return v_r_304_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17(uint8_t v___x_307_, lean_object* v_as_308_, size_t v_sz_309_, size_t v_i_310_, lean_object* v_b_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_){
_start:
{
uint8_t v___x_319_; 
v___x_319_ = lean_usize_dec_lt(v_i_310_, v_sz_309_);
if (v___x_319_ == 0)
{
uint8_t v_tag_320_; 
v_tag_320_ = 0;
struct lean_results_1 _res = {v_b_311_, v_tag_320_};
return _res;
}
else
{
lean_object* v_snd_321_; lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_354_; 
v_snd_321_ = lean_ctor_get(v_b_311_, 1);
v_isSharedCheck_354_ = !lean_is_exclusive(v_b_311_);
if (v_isSharedCheck_354_ == 0)
{
lean_object* v_unused_355_; 
v_unused_355_ = lean_ctor_get(v_b_311_, 0);
lean_dec(v_unused_355_);
v___x_323_ = v_b_311_;
v_isShared_324_ = v_isSharedCheck_354_;
goto v_resetjp_322_;
}
else
{
lean_inc(v_snd_321_);
lean_dec(v_b_311_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_354_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_325_; lean_object* v_a_327_; lean_object* v_a_335_; 
v___x_325_ = lean_box(0);
v_a_335_ = lean_array_uget_borrowed(v_as_308_, v_i_310_);
if (!lean_is_scalar(v_a_335_))
{
lean_object* v_val_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___y_343_; uint8_t v___y_344_; 
lean_dec(v_snd_321_);
v_val_336_ = lean_ctor_get(v_a_335_, 0);
v___x_337_ = lean_box(0);
v___x_338_ = l_Lean_LocalDecl_type(v_val_336_);
v___x_339_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0));
v___x_340_ = l_Lean_LocalDecl_userName(v_val_336_);
v___x_341_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_340_, v___x_307_);
v___x_342_ = lean_string_append(v___x_339_, v___x_341_);
lean_dec_ref(v___x_341_);
lean_inc_ref(v___x_342_);
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared(v___x_338_, v___x_342_, v___y_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_);
v___y_343_ = _res.v0;
v___y_344_ = _res.v1;
}
if (v___y_344_ == 0)
{
uint8_t v___x_345_; lean_object* v___x_346_; 
lean_dec(v___y_343_);
v___x_345_ = 0;
v___x_346_ = l_Lean_LocalDecl_value_x3f(v_val_336_, v___x_345_);
if (lean_obj_tag(v___x_346_) == 1)
{
lean_object* v_val_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___y_350_; uint8_t v___y_351_; 
v_val_347_ = lean_ctor_get(v___x_346_, 0);
lean_inc(v_val_347_);
lean_dec_ref_known(v___x_346_, 1);
v___x_348_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1));
v___x_349_ = lean_string_append(v___x_342_, v___x_348_);
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared(v_val_347_, v___x_349_, v___y_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_);
v___y_350_ = _res.v0;
v___y_351_ = _res.v1;
}
if (v___y_351_ == 0)
{
lean_dec(v___y_350_);
v_a_327_ = v___x_337_;
goto v___jp_326_;
}
else
{
uint8_t v_tag_352_; 
lean_del_object(v___x_323_);
v_tag_352_ = 1;
struct lean_results_1 _res = {v___y_350_, v_tag_352_};
return _res;
}
}
else
{
lean_dec(v___x_346_);
lean_dec_ref(v___x_342_);
v_a_327_ = v___x_337_;
goto v___jp_326_;
}
}
else
{
uint8_t v_tag_353_; 
lean_dec_ref(v___x_342_);
lean_del_object(v___x_323_);
v_tag_353_ = 1;
struct lean_results_1 _res = {v___y_343_, v_tag_353_};
return _res;
}
}
else
{
v_a_327_ = v_snd_321_;
goto v___jp_326_;
}
v___jp_326_:
{
lean_object* v___x_329_; 
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 1, v_a_327_);
lean_ctor_set(v___x_323_, 0, v___x_325_);
v___x_329_ = v___x_323_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v___x_325_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_a_327_);
v___x_329_ = v_reuseFailAlloc_334_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
size_t v___x_330_; size_t v___x_331_; 
v___x_330_ = ((size_t)1ULL);
v___x_331_ = lean_usize_add(v_i_310_, v___x_330_);
v_i_310_ = v___x_331_;
v_b_311_ = v___x_329_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___boxed(lean_object* v___x_356_, lean_object* v_as_357_, lean_object* v_sz_358_, lean_object* v_i_359_, lean_object* v_b_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_){
_start:
{
uint8_t v___x_19623__boxed_368_; size_t v_sz_boxed_369_; size_t v_i_boxed_370_; lean_object* v_res_371_; 
v___x_19623__boxed_368_ = lean_unbox(v___x_356_);
v_sz_boxed_369_ = lean_unbox_usize(v_sz_358_);
lean_dec(v_sz_358_);
v_i_boxed_370_ = lean_unbox_usize(v_i_359_);
lean_dec(v_i_359_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17(v___x_19623__boxed_368_, v_as_357_, v_sz_boxed_369_, v_i_boxed_370_, v_b_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v___y_362_);
lean_dec_ref(v___y_361_);
lean_dec_ref(v_as_357_);
return v_res_371_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9(uint8_t v___x_372_, lean_object* v_as_373_, size_t v_sz_374_, size_t v_i_375_, lean_object* v_b_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
uint8_t v___x_384_; 
v___x_384_ = lean_usize_dec_lt(v_i_375_, v_sz_374_);
if (v___x_384_ == 0)
{
uint8_t v_tag_385_; 
v_tag_385_ = 0;
struct lean_results_1 _res = {v_b_376_, v_tag_385_};
return _res;
}
else
{
lean_object* v_snd_386_; lean_object* v___x_388_; uint8_t v_isShared_389_; uint8_t v_isSharedCheck_419_; 
v_snd_386_ = lean_ctor_get(v_b_376_, 1);
v_isSharedCheck_419_ = !lean_is_exclusive(v_b_376_);
if (v_isSharedCheck_419_ == 0)
{
lean_object* v_unused_420_; 
v_unused_420_ = lean_ctor_get(v_b_376_, 0);
lean_dec(v_unused_420_);
v___x_388_ = v_b_376_;
v_isShared_389_ = v_isSharedCheck_419_;
goto v_resetjp_387_;
}
else
{
lean_inc(v_snd_386_);
lean_dec(v_b_376_);
v___x_388_ = lean_box(0);
v_isShared_389_ = v_isSharedCheck_419_;
goto v_resetjp_387_;
}
v_resetjp_387_:
{
lean_object* v___x_390_; lean_object* v_a_392_; lean_object* v_a_400_; 
v___x_390_ = lean_box(0);
v_a_400_ = lean_array_uget_borrowed(v_as_373_, v_i_375_);
if (!lean_is_scalar(v_a_400_))
{
lean_object* v_val_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___y_408_; uint8_t v___y_409_; 
lean_dec(v_snd_386_);
v_val_401_ = lean_ctor_get(v_a_400_, 0);
v___x_402_ = lean_box(0);
v___x_403_ = l_Lean_LocalDecl_type(v_val_401_);
v___x_404_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0));
v___x_405_ = l_Lean_LocalDecl_userName(v_val_401_);
v___x_406_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_405_, v___x_372_);
v___x_407_ = lean_string_append(v___x_404_, v___x_406_);
lean_dec_ref(v___x_406_);
lean_inc_ref(v___x_407_);
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared(v___x_403_, v___x_407_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v___y_408_ = _res.v0;
v___y_409_ = _res.v1;
}
if (v___y_409_ == 0)
{
uint8_t v___x_410_; lean_object* v___x_411_; 
lean_dec(v___y_408_);
v___x_410_ = 0;
v___x_411_ = l_Lean_LocalDecl_value_x3f(v_val_401_, v___x_410_);
if (lean_obj_tag(v___x_411_) == 1)
{
lean_object* v_val_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
v_val_412_ = lean_ctor_get(v___x_411_, 0);
lean_inc(v_val_412_);
lean_dec_ref_known(v___x_411_, 1);
v___x_413_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1));
v___x_414_ = lean_string_append(v___x_407_, v___x_413_);
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared(v_val_412_, v___x_414_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
lean_dec(v___y_415_);
v_a_392_ = v___x_402_;
goto v___jp_391_;
}
else
{
uint8_t v_tag_417_; 
lean_del_object(v___x_388_);
v_tag_417_ = 1;
struct lean_results_1 _res = {v___y_415_, v_tag_417_};
return _res;
}
}
else
{
lean_dec(v___x_411_);
lean_dec_ref(v___x_407_);
v_a_392_ = v___x_402_;
goto v___jp_391_;
}
}
else
{
uint8_t v_tag_418_; 
lean_dec_ref(v___x_407_);
lean_del_object(v___x_388_);
v_tag_418_ = 1;
struct lean_results_1 _res = {v___y_408_, v_tag_418_};
return _res;
}
}
else
{
v_a_392_ = v_snd_386_;
goto v___jp_391_;
}
v___jp_391_:
{
lean_object* v___x_394_; 
if (v_isShared_389_ == 0)
{
lean_ctor_set(v___x_388_, 1, v_a_392_);
lean_ctor_set(v___x_388_, 0, v___x_390_);
v___x_394_ = v___x_388_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v_a_392_);
v___x_394_ = v_reuseFailAlloc_399_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
size_t v___x_395_; size_t v___x_396_; 
v___x_395_ = ((size_t)1ULL);
v___x_396_ = lean_usize_add(v_i_375_, v___x_395_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17(v___x_372_, v_as_373_, v_sz_374_, v___x_396_, v___x_394_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9___boxed(lean_object* v___x_421_, lean_object* v_as_422_, lean_object* v_sz_423_, lean_object* v_i_424_, lean_object* v_b_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_){
_start:
{
uint8_t v___x_19730__boxed_433_; size_t v_sz_boxed_434_; size_t v_i_boxed_435_; lean_object* v_res_436_; 
v___x_19730__boxed_433_ = lean_unbox(v___x_421_);
v_sz_boxed_434_ = lean_unbox_usize(v_sz_423_);
lean_dec(v_sz_423_);
v_i_boxed_435_ = lean_unbox_usize(v_i_424_);
lean_dec(v_i_424_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9(v___x_19730__boxed_433_, v_as_422_, v_sz_boxed_434_, v_i_boxed_435_, v_b_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec(v___y_427_);
lean_dec_ref(v___y_426_);
lean_dec_ref(v_as_422_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(lean_object* v_init_437_, uint8_t v___x_438_, lean_object* v_n_439_, lean_object* v_b_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
if (lean_ptr_tag(v_n_439_) == 0)
{
lean_object* v_cs_448_; lean_object* v___x_449_; lean_object* v___x_450_; size_t v_sz_451_; size_t v___x_452_; lean_object* v___y_453_; uint8_t v___y_454_; 
v_cs_448_ = lean_ctor_get(v_n_439_, 0);
v___x_449_ = lean_box(0);
v___x_450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_450_, 0, v___x_449_);
lean_ctor_set(v___x_450_, 1, v_b_440_);
v_sz_451_ = lean_array_size(v_cs_448_);
v___x_452_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8(v_init_437_, v___x_438_, v_cs_448_, v_sz_451_, v___x_452_, v___x_450_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_);
v___y_453_ = _res.v0;
v___y_454_ = _res.v1;
}
if (v___y_454_ == 0)
{
lean_object* v_fst_455_; 
v_fst_455_ = lean_ctor_get(v___y_453_, 0);
if (!lean_is_scalar(v_fst_455_))
{
lean_object* v_val_459_; uint8_t v_tag_460_; 
lean_inc_ref(v_fst_455_);
lean_dec(v___y_453_);
v_val_459_ = lean_ctor_get(v_fst_455_, 0);
lean_inc(v_val_459_);
lean_dec_ref_known(v_fst_455_, 1);
v_tag_460_ = 0;
struct lean_results_1 _res = {v_val_459_, v_tag_460_};
return _res;
}
else
{
lean_object* v_snd_456_; lean_object* v___x_457_; uint8_t v_tag_458_; 
v_snd_456_ = lean_ctor_get(v___y_453_, 1);
lean_inc(v_snd_456_);
lean_dec(v___y_453_);
v___x_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_457_, 0, v_snd_456_);
v_tag_458_ = 0;
struct lean_results_1 _res = {v___x_457_, v_tag_458_};
return _res;
}
}
else
{
uint8_t v_tag_461_; 
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_453_, v_tag_461_};
return _res;
}
}
else
{
lean_object* v_vs_462_; lean_object* v___x_463_; lean_object* v___x_464_; size_t v_sz_465_; size_t v___x_466_; lean_object* v___y_467_; uint8_t v___y_468_; 
v_vs_462_ = lean_ctor_get(v_n_439_, 0);
v___x_463_ = lean_box(0);
v___x_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_464_, 0, v___x_463_);
lean_ctor_set(v___x_464_, 1, v_b_440_);
v_sz_465_ = lean_array_size(v_vs_462_);
v___x_466_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9(v___x_438_, v_vs_462_, v_sz_465_, v___x_466_, v___x_464_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_);
v___y_467_ = _res.v0;
v___y_468_ = _res.v1;
}
if (v___y_468_ == 0)
{
lean_object* v_fst_469_; 
v_fst_469_ = lean_ctor_get(v___y_467_, 0);
if (!lean_is_scalar(v_fst_469_))
{
lean_object* v_val_473_; uint8_t v_tag_474_; 
lean_inc_ref(v_fst_469_);
lean_dec(v___y_467_);
v_val_473_ = lean_ctor_get(v_fst_469_, 0);
lean_inc(v_val_473_);
lean_dec_ref_known(v_fst_469_, 1);
v_tag_474_ = 0;
struct lean_results_1 _res = {v_val_473_, v_tag_474_};
return _res;
}
else
{
lean_object* v_snd_470_; lean_object* v___x_471_; uint8_t v_tag_472_; 
v_snd_470_ = lean_ctor_get(v___y_467_, 1);
lean_inc(v_snd_470_);
lean_dec(v___y_467_);
v___x_471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_471_, 0, v_snd_470_);
v_tag_472_ = 0;
struct lean_results_1 _res = {v___x_471_, v_tag_472_};
return _res;
}
}
else
{
uint8_t v_tag_475_; 
v_tag_475_ = 1;
struct lean_results_1 _res = {v___y_467_, v_tag_475_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8(lean_object* v_init_476_, uint8_t v___x_477_, lean_object* v_as_478_, size_t v_sz_479_, size_t v_i_480_, lean_object* v_b_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
uint8_t v___x_489_; 
v___x_489_ = lean_usize_dec_lt(v_i_480_, v_sz_479_);
if (v___x_489_ == 0)
{
uint8_t v_tag_490_; 
v_tag_490_ = 0;
struct lean_results_1 _res = {v_b_481_, v_tag_490_};
return _res;
}
else
{
lean_object* v_snd_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_513_; 
v_snd_491_ = lean_ctor_get(v_b_481_, 1);
v_isSharedCheck_513_ = !lean_is_exclusive(v_b_481_);
if (v_isSharedCheck_513_ == 0)
{
lean_object* v_unused_514_; 
v_unused_514_ = lean_ctor_get(v_b_481_, 0);
lean_dec(v_unused_514_);
v___x_493_ = v_b_481_;
v_isShared_494_ = v_isSharedCheck_513_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_snd_491_);
lean_dec(v_b_481_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_513_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; lean_object* v_a_496_; lean_object* v___y_497_; uint8_t v___y_498_; 
v___x_495_ = lean_box(0);
v_a_496_ = lean_array_uget_borrowed(v_as_478_, v_i_480_);
lean_inc(v_snd_491_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(v_init_476_, v___x_477_, v_a_496_, v_snd_491_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
v___y_497_ = _res.v0;
v___y_498_ = _res.v1;
}
if (v___y_498_ == 0)
{
if (lean_obj_tag(v___y_497_) == 0)
{
lean_object* v___x_499_; lean_object* v___x_501_; 
v___x_499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_499_, 0, v___y_497_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 0, v___x_499_);
v___x_501_ = v___x_493_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_499_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_snd_491_);
v___x_501_ = v_reuseFailAlloc_503_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
uint8_t v_tag_502_; 
v_tag_502_ = 0;
struct lean_results_1 _res = {v___x_501_, v_tag_502_};
return _res;
}
}
else
{
lean_object* v_a_504_; lean_object* v___x_506_; 
lean_dec(v_snd_491_);
v_a_504_ = lean_ctor_get(v___y_497_, 0);
lean_inc(v_a_504_);
lean_dec_ref_known(v___y_497_, 1);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 1, v_a_504_);
lean_ctor_set(v___x_493_, 0, v___x_495_);
v___x_506_ = v___x_493_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_a_504_);
v___x_506_ = v_reuseFailAlloc_511_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
size_t v___x_507_; size_t v___x_508_; 
v___x_507_ = ((size_t)1ULL);
v___x_508_ = lean_usize_add(v_i_480_, v___x_507_);
v_i_480_ = v___x_508_;
v_b_481_ = v___x_506_;
goto _start;
}
}
}
else
{
uint8_t v_tag_512_; 
lean_del_object(v___x_493_);
lean_dec(v_snd_491_);
v_tag_512_ = 1;
struct lean_results_1 _res = {v___y_497_, v_tag_512_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8___boxed(lean_object* v_init_515_, lean_object* v___x_516_, lean_object* v_as_517_, lean_object* v_sz_518_, lean_object* v_i_519_, lean_object* v_b_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
uint8_t v___x_19841__boxed_528_; size_t v_sz_boxed_529_; size_t v_i_boxed_530_; lean_object* v_res_531_; 
v___x_19841__boxed_528_ = lean_unbox(v___x_516_);
v_sz_boxed_529_ = lean_unbox_usize(v_sz_518_);
lean_dec(v_sz_518_);
v_i_boxed_530_ = lean_unbox_usize(v_i_519_);
lean_dec(v_i_519_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8(v_init_515_, v___x_19841__boxed_528_, v_as_517_, v_sz_boxed_529_, v_i_boxed_530_, v_b_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_);
v_res_531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_531_, 0, _res.v0);
}
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
lean_dec(v___y_522_);
lean_dec_ref(v___y_521_);
lean_dec_ref(v_as_517_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5___boxed(lean_object* v_init_532_, lean_object* v___x_533_, lean_object* v_n_534_, lean_object* v_b_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
uint8_t v___x_19865__boxed_543_; lean_object* v_res_544_; 
v___x_19865__boxed_543_ = lean_unbox(v___x_533_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(v_init_532_, v___x_19865__boxed_543_, v_n_534_, v_b_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_544_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec_ref(v_n_534_);
return v_res_544_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11(uint8_t v___x_545_, lean_object* v_as_546_, size_t v_sz_547_, size_t v_i_548_, lean_object* v_b_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
uint8_t v___x_557_; 
v___x_557_ = lean_usize_dec_lt(v_i_548_, v_sz_547_);
if (v___x_557_ == 0)
{
uint8_t v_tag_558_; 
v_tag_558_ = 0;
struct lean_results_1 _res = {v_b_549_, v_tag_558_};
return _res;
}
else
{
lean_object* v_snd_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_592_; 
v_snd_559_ = lean_ctor_get(v_b_549_, 1);
v_isSharedCheck_592_ = !lean_is_exclusive(v_b_549_);
if (v_isSharedCheck_592_ == 0)
{
lean_object* v_unused_593_; 
v_unused_593_ = lean_ctor_get(v_b_549_, 0);
lean_dec(v_unused_593_);
v___x_561_ = v_b_549_;
v_isShared_562_ = v_isSharedCheck_592_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_snd_559_);
lean_dec(v_b_549_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_592_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_563_; lean_object* v_a_565_; lean_object* v_a_573_; 
v___x_563_ = lean_box(0);
v_a_573_ = lean_array_uget_borrowed(v_as_546_, v_i_548_);
if (!lean_is_scalar(v_a_573_))
{
lean_object* v_val_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___y_581_; uint8_t v___y_582_; 
lean_dec(v_snd_559_);
v_val_574_ = lean_ctor_get(v_a_573_, 0);
v___x_575_ = lean_box(0);
v___x_576_ = l_Lean_LocalDecl_type(v_val_574_);
v___x_577_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0));
v___x_578_ = l_Lean_LocalDecl_userName(v_val_574_);
v___x_579_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_578_, v___x_545_);
v___x_580_ = lean_string_append(v___x_577_, v___x_579_);
lean_dec_ref(v___x_579_);
lean_inc_ref(v___x_580_);
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared(v___x_576_, v___x_580_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v___y_581_ = _res.v0;
v___y_582_ = _res.v1;
}
if (v___y_582_ == 0)
{
uint8_t v___x_583_; lean_object* v___x_584_; 
lean_dec(v___y_581_);
v___x_583_ = 0;
v___x_584_ = l_Lean_LocalDecl_value_x3f(v_val_574_, v___x_583_);
if (lean_obj_tag(v___x_584_) == 1)
{
lean_object* v_val_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___y_588_; uint8_t v___y_589_; 
v_val_585_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_val_585_);
lean_dec_ref_known(v___x_584_, 1);
v___x_586_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1));
v___x_587_ = lean_string_append(v___x_580_, v___x_586_);
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared(v_val_585_, v___x_587_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
v___y_588_ = _res.v0;
v___y_589_ = _res.v1;
}
if (v___y_589_ == 0)
{
lean_dec(v___y_588_);
v_a_565_ = v___x_575_;
goto v___jp_564_;
}
else
{
uint8_t v_tag_590_; 
lean_del_object(v___x_561_);
v_tag_590_ = 1;
struct lean_results_1 _res = {v___y_588_, v_tag_590_};
return _res;
}
}
else
{
lean_dec(v___x_584_);
lean_dec_ref(v___x_580_);
v_a_565_ = v___x_575_;
goto v___jp_564_;
}
}
else
{
uint8_t v_tag_591_; 
lean_dec_ref(v___x_580_);
lean_del_object(v___x_561_);
v_tag_591_ = 1;
struct lean_results_1 _res = {v___y_581_, v_tag_591_};
return _res;
}
}
else
{
v_a_565_ = v_snd_559_;
goto v___jp_564_;
}
v___jp_564_:
{
lean_object* v___x_567_; 
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 1, v_a_565_);
lean_ctor_set(v___x_561_, 0, v___x_563_);
v___x_567_ = v___x_561_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v___x_563_);
lean_ctor_set(v_reuseFailAlloc_572_, 1, v_a_565_);
v___x_567_ = v_reuseFailAlloc_572_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
size_t v___x_568_; size_t v___x_569_; 
v___x_568_ = ((size_t)1ULL);
v___x_569_ = lean_usize_add(v_i_548_, v___x_568_);
v_i_548_ = v___x_569_;
v_b_549_ = v___x_567_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11___boxed(lean_object* v___x_594_, lean_object* v_as_595_, lean_object* v_sz_596_, lean_object* v_i_597_, lean_object* v_b_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_){
_start:
{
uint8_t v___x_19993__boxed_606_; size_t v_sz_boxed_607_; size_t v_i_boxed_608_; lean_object* v_res_609_; 
v___x_19993__boxed_606_ = lean_unbox(v___x_594_);
v_sz_boxed_607_ = lean_unbox_usize(v_sz_596_);
lean_dec(v_sz_596_);
v_i_boxed_608_ = lean_unbox_usize(v_i_597_);
lean_dec(v_i_597_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11(v___x_19993__boxed_606_, v_as_595_, v_sz_boxed_607_, v_i_boxed_608_, v_b_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v___y_604_);
lean_dec_ref(v___y_603_);
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
lean_dec_ref(v_as_595_);
return v_res_609_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6(uint8_t v___x_610_, lean_object* v_as_611_, size_t v_sz_612_, size_t v_i_613_, lean_object* v_b_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
uint8_t v___x_622_; 
v___x_622_ = lean_usize_dec_lt(v_i_613_, v_sz_612_);
if (v___x_622_ == 0)
{
uint8_t v_tag_623_; 
v_tag_623_ = 0;
struct lean_results_1 _res = {v_b_614_, v_tag_623_};
return _res;
}
else
{
lean_object* v_snd_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_657_; 
v_snd_624_ = lean_ctor_get(v_b_614_, 1);
v_isSharedCheck_657_ = !lean_is_exclusive(v_b_614_);
if (v_isSharedCheck_657_ == 0)
{
lean_object* v_unused_658_; 
v_unused_658_ = lean_ctor_get(v_b_614_, 0);
lean_dec(v_unused_658_);
v___x_626_ = v_b_614_;
v_isShared_627_ = v_isSharedCheck_657_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_snd_624_);
lean_dec(v_b_614_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_657_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_628_; lean_object* v_a_630_; lean_object* v_a_638_; 
v___x_628_ = lean_box(0);
v_a_638_ = lean_array_uget_borrowed(v_as_611_, v_i_613_);
if (!lean_is_scalar(v_a_638_))
{
lean_object* v_val_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___y_646_; uint8_t v___y_647_; 
lean_dec(v_snd_624_);
v_val_639_ = lean_ctor_get(v_a_638_, 0);
v___x_640_ = lean_box(0);
v___x_641_ = l_Lean_LocalDecl_type(v_val_639_);
v___x_642_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0));
v___x_643_ = l_Lean_LocalDecl_userName(v_val_639_);
v___x_644_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_643_, v___x_610_);
v___x_645_ = lean_string_append(v___x_642_, v___x_644_);
lean_dec_ref(v___x_644_);
lean_inc_ref(v___x_645_);
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared(v___x_641_, v___x_645_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
v___y_646_ = _res.v0;
v___y_647_ = _res.v1;
}
if (v___y_647_ == 0)
{
uint8_t v___x_648_; lean_object* v___x_649_; 
lean_dec(v___y_646_);
v___x_648_ = 0;
v___x_649_ = l_Lean_LocalDecl_value_x3f(v_val_639_, v___x_648_);
if (lean_obj_tag(v___x_649_) == 1)
{
lean_object* v_val_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___y_653_; uint8_t v___y_654_; 
v_val_650_ = lean_ctor_get(v___x_649_, 0);
lean_inc(v_val_650_);
lean_dec_ref_known(v___x_649_, 1);
v___x_651_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1));
v___x_652_ = lean_string_append(v___x_645_, v___x_651_);
{
struct lean_results_1 _res = l_Lean_Expr_checkMaxShared(v_val_650_, v___x_652_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
if (v___y_654_ == 0)
{
lean_dec(v___y_653_);
v_a_630_ = v___x_640_;
goto v___jp_629_;
}
else
{
uint8_t v_tag_655_; 
lean_del_object(v___x_626_);
v_tag_655_ = 1;
struct lean_results_1 _res = {v___y_653_, v_tag_655_};
return _res;
}
}
else
{
lean_dec(v___x_649_);
lean_dec_ref(v___x_645_);
v_a_630_ = v___x_640_;
goto v___jp_629_;
}
}
else
{
uint8_t v_tag_656_; 
lean_dec_ref(v___x_645_);
lean_del_object(v___x_626_);
v_tag_656_ = 1;
struct lean_results_1 _res = {v___y_646_, v_tag_656_};
return _res;
}
}
else
{
v_a_630_ = v_snd_624_;
goto v___jp_629_;
}
v___jp_629_:
{
lean_object* v___x_632_; 
if (v_isShared_627_ == 0)
{
lean_ctor_set(v___x_626_, 1, v_a_630_);
lean_ctor_set(v___x_626_, 0, v___x_628_);
v___x_632_ = v___x_626_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v___x_628_);
lean_ctor_set(v_reuseFailAlloc_637_, 1, v_a_630_);
v___x_632_ = v_reuseFailAlloc_637_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
size_t v___x_633_; size_t v___x_634_; 
v___x_633_ = ((size_t)1ULL);
v___x_634_ = lean_usize_add(v_i_613_, v___x_633_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11(v___x_610_, v_as_611_, v_sz_612_, v___x_634_, v___x_632_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6___boxed(lean_object* v___x_659_, lean_object* v_as_660_, lean_object* v_sz_661_, lean_object* v_i_662_, lean_object* v_b_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
uint8_t v___x_20098__boxed_671_; size_t v_sz_boxed_672_; size_t v_i_boxed_673_; lean_object* v_res_674_; 
v___x_20098__boxed_671_ = lean_unbox(v___x_659_);
v_sz_boxed_672_ = lean_unbox_usize(v_sz_661_);
lean_dec(v_sz_661_);
v_i_boxed_673_ = lean_unbox_usize(v_i_662_);
lean_dec(v_i_662_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6(v___x_20098__boxed_671_, v_as_660_, v_sz_boxed_672_, v_i_boxed_673_, v_b_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_, v___y_669_);
v_res_674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_674_, 0, _res.v0);
}
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
lean_dec(v___y_667_);
lean_dec_ref(v___y_666_);
lean_dec(v___y_665_);
lean_dec_ref(v___y_664_);
lean_dec_ref(v_as_660_);
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4(uint8_t v___x_675_, lean_object* v_t_676_, lean_object* v_init_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
lean_object* v_root_685_; lean_object* v_tail_686_; lean_object* v___y_687_; uint8_t v___y_688_; 
v_root_685_ = lean_ctor_get(v_t_676_, 0);
v_tail_686_ = lean_ctor_get(v_t_676_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(v_init_677_, v___x_675_, v_root_685_, v_init_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_);
v___y_687_ = _res.v0;
v___y_688_ = _res.v1;
}
if (v___y_688_ == 0)
{
if (lean_obj_tag(v___y_687_) == 0)
{
lean_object* v_a_689_; uint8_t v_tag_690_; 
v_a_689_ = lean_ctor_get(v___y_687_, 0);
lean_inc(v_a_689_);
lean_dec_ref_known(v___y_687_, 1);
v_tag_690_ = 0;
struct lean_results_1 _res = {v_a_689_, v_tag_690_};
return _res;
}
else
{
lean_object* v_a_691_; lean_object* v___x_692_; lean_object* v___x_693_; size_t v_sz_694_; size_t v___x_695_; lean_object* v___y_696_; uint8_t v___y_697_; 
v_a_691_ = lean_ctor_get(v___y_687_, 0);
lean_inc(v_a_691_);
lean_dec_ref_known(v___y_687_, 1);
v___x_692_ = lean_box(0);
v___x_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
lean_ctor_set(v___x_693_, 1, v_a_691_);
v_sz_694_ = lean_array_size(v_tail_686_);
v___x_695_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6(v___x_675_, v_tail_686_, v_sz_694_, v___x_695_, v___x_693_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_);
v___y_696_ = _res.v0;
v___y_697_ = _res.v1;
}
if (v___y_697_ == 0)
{
lean_object* v_fst_698_; 
v_fst_698_ = lean_ctor_get(v___y_696_, 0);
if (!lean_is_scalar(v_fst_698_))
{
lean_object* v_val_701_; uint8_t v_tag_702_; 
lean_inc_ref(v_fst_698_);
lean_dec(v___y_696_);
v_val_701_ = lean_ctor_get(v_fst_698_, 0);
lean_inc(v_val_701_);
lean_dec_ref_known(v_fst_698_, 1);
v_tag_702_ = 0;
struct lean_results_1 _res = {v_val_701_, v_tag_702_};
return _res;
}
else
{
lean_object* v_snd_699_; uint8_t v_tag_700_; 
v_snd_699_ = lean_ctor_get(v___y_696_, 1);
lean_inc(v_snd_699_);
lean_dec(v___y_696_);
v_tag_700_ = 0;
struct lean_results_1 _res = {v_snd_699_, v_tag_700_};
return _res;
}
}
else
{
uint8_t v_tag_703_; 
v_tag_703_ = 1;
struct lean_results_1 _res = {v___y_696_, v_tag_703_};
return _res;
}
}
}
else
{
uint8_t v_tag_704_; 
v_tag_704_ = 1;
struct lean_results_1 _res = {v___y_687_, v_tag_704_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4___boxed(lean_object* v___x_705_, lean_object* v_t_706_, lean_object* v_init_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_){
_start:
{
uint8_t v___x_20201__boxed_715_; lean_object* v_res_716_; 
v___x_20201__boxed_715_ = lean_unbox(v___x_705_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4(v___x_20201__boxed_715_, v_t_706_, v_init_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_, v___y_713_);
v_res_716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_716_, 0, _res.v0);
}
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec(v___y_711_);
lean_dec_ref(v___y_710_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec_ref(v_t_706_);
return v_res_716_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1(void){
_start:
{
lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_718_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__0));
v___x_719_ = l_Lean_stringToMessageData(v___x_718_);
return v___x_719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0(uint8_t v___x_720_, lean_object* v___x_721_, lean_object* v___x_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v___y_737_; uint8_t v___y_738_; 
{
struct lean_results_1 _res = l_Lean_MVarId_checkMaxShared(v___x_721_, v___x_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
v___y_737_ = _res.v0;
v___y_738_ = _res.v1;
}
if (v___y_738_ == 0)
{
lean_object* v_lctx_739_; lean_object* v_decls_740_; uint8_t v___x_741_; 
lean_dec(v___y_737_);
v_lctx_739_ = lean_ctor_get(v___y_725_, 2);
v_decls_740_ = lean_ctor_get(v_lctx_739_, 1);
v___x_741_ = l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5(v___x_720_, v_decls_740_);
if (v___x_741_ == 0)
{
goto v___jp_730_;
}
else
{
lean_object* v___x_742_; lean_object* v___y_743_; uint8_t v___y_744_; 
v___x_742_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(v___x_742_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
v___y_743_ = _res.v0;
v___y_744_ = _res.v1;
}
if (v___y_744_ == 0)
{
lean_dec(v___y_743_);
goto v___jp_730_;
}
else
{
struct lean_results_1 _res = {v___y_743_, v___y_744_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_737_, v___y_738_};
return _res;
}
v___jp_730_:
{
lean_object* v_lctx_731_; lean_object* v_decls_732_; lean_object* v___x_733_; lean_object* v___y_734_; uint8_t v___y_735_; 
v_lctx_731_ = lean_ctor_get(v___y_725_, 2);
v_decls_732_ = lean_ctor_get(v_lctx_731_, 1);
v___x_733_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4(v___x_720_, v_decls_732_, v___x_733_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
if (v___y_735_ == 0)
{
uint8_t v_tag_736_; 
lean_dec(v___y_734_);
v_tag_736_ = 0;
struct lean_results_1 _res = {v___x_733_, v_tag_736_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_734_, v___y_735_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___boxed(lean_object* v___x_745_, lean_object* v___x_746_, lean_object* v___x_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
uint8_t v___x_20268__boxed_755_; lean_object* v_res_756_; 
v___x_20268__boxed_755_ = lean_unbox(v___x_745_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0(v___x_20268__boxed_755_, v___x_746_, v___x_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_);
v_res_756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_756_, 0, _res.v0);
}
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
return v_res_756_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8(uint8_t v___x_758_, lean_object* v_as_759_, size_t v_i_760_, size_t v_stop_761_, lean_object* v_b_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_){
_start:
{
uint8_t v___x_770_; 
v___x_770_ = lean_usize_dec_eq(v_i_760_, v_stop_761_);
if (v___x_770_ == 0)
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___f_774_; lean_object* v___y_775_; uint8_t v___y_776_; 
v___x_771_ = lean_array_uget_borrowed(v_as_759_, v_i_760_);
v___x_772_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___closed__0));
v___x_773_ = lean_box(v___x_758_);
lean_inc_n(v___x_771_, 2);
v___f_774_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___boxed), 10, 3);
lean_closure_set(v___f_774_, 0, v___x_773_);
lean_closure_set(v___f_774_, 1, v___x_771_);
lean_closure_set(v___f_774_, 2, v___x_772_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(v___x_771_, v___f_774_, v___y_763_, v___y_764_, v___y_765_, v___y_766_, v___y_767_, v___y_768_);
v___y_775_ = _res.v0;
v___y_776_ = _res.v1;
}
if (v___y_776_ == 0)
{
size_t v___x_777_; size_t v___x_778_; 
v___x_777_ = ((size_t)1ULL);
v___x_778_ = lean_usize_add(v_i_760_, v___x_777_);
v_i_760_ = v___x_778_;
v_b_762_ = v___y_775_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_775_, v___y_776_};
return _res;
}
}
else
{
uint8_t v_tag_781_; 
v_tag_781_ = 0;
struct lean_results_1 _res = {v_b_762_, v_tag_781_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___boxed(lean_object* v___x_782_, lean_object* v_as_783_, lean_object* v_i_784_, lean_object* v_stop_785_, lean_object* v_b_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
uint8_t v___x_20330__boxed_794_; size_t v_i_boxed_795_; size_t v_stop_boxed_796_; lean_object* v_res_797_; 
v___x_20330__boxed_794_ = lean_unbox(v___x_782_);
v_i_boxed_795_ = lean_unbox_usize(v_i_784_);
lean_dec(v_i_784_);
v_stop_boxed_796_ = lean_unbox_usize(v_stop_785_);
lean_dec(v_stop_785_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8(v___x_20330__boxed_794_, v_as_783_, v_i_boxed_795_, v_stop_boxed_796_, v_b_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_);
v_res_797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_797_, 0, _res.v0);
}
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec_ref(v_as_783_);
return v_res_797_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2(lean_object* v___x_798_, lean_object* v___x_799_, uint8_t v___x_800_, lean_object* v_holes_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
lean_object* v___x_809_; uint8_t v___x_810_; 
v___x_809_ = lean_box(0);
v___x_810_ = lean_nat_dec_lt(v___x_798_, v___x_799_);
if (v___x_810_ == 0)
{
uint8_t v_tag_811_; 
v_tag_811_ = 0;
struct lean_results_1 _res = {v___x_809_, v_tag_811_};
return _res;
}
else
{
size_t v___x_812_; size_t v___x_813_; 
v___x_812_ = ((size_t)0ULL);
v___x_813_ = lean_usize_of_nat(v___x_799_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8(v___x_800_, v_holes_801_, v___x_812_, v___x_813_, v___x_809_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2___boxed(lean_object* v___x_816_, lean_object* v___x_817_, lean_object* v___x_818_, lean_object* v_holes_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
uint8_t v___x_20384__boxed_827_; lean_object* v_res_828_; 
v___x_20384__boxed_827_ = lean_unbox(v___x_818_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2(v___x_816_, v___x_817_, v___x_20384__boxed_827_, v_holes_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
v_res_828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_828_, 0, _res.v0);
}
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec_ref(v_holes_819_);
lean_dec(v___x_817_);
lean_dec(v___x_816_);
return v_res_828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(lean_object* v_msg_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
lean_object* v_ref_835_; lean_object* v___y_836_; uint8_t v___y_837_; lean_object* v___x_838_; uint8_t v_tag_839_; 
v_ref_835_ = lean_ctor_get(v___y_832_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(v_msg_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_);
v___y_836_ = _res.v0;
v___y_837_ = _res.v1;
}
lean_inc(v_ref_835_);
v___x_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_838_, 0, v_ref_835_);
lean_ctor_set(v___x_838_, 1, v___y_836_);
v_tag_839_ = 1;
struct lean_results_1 _res = {v___x_838_, v_tag_839_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg___boxed(lean_object* v_msg_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
lean_object* v_res_846_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(v_msg_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_);
v_res_846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_846_, 0, _res.v0);
}
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17___redArg(lean_object* v_x_847_, lean_object* v_x_848_, lean_object* v_x_849_, lean_object* v_x_850_){
_start:
{
lean_object* v_ks_851_; lean_object* v_vs_852_; lean_object* v___x_854_; uint8_t v_isShared_855_; uint8_t v_isSharedCheck_876_; 
v_ks_851_ = lean_ctor_get(v_x_847_, 0);
v_vs_852_ = lean_ctor_get(v_x_847_, 1);
v_isSharedCheck_876_ = !lean_is_exclusive(v_x_847_);
if (v_isSharedCheck_876_ == 0)
{
v___x_854_ = v_x_847_;
v_isShared_855_ = v_isSharedCheck_876_;
goto v_resetjp_853_;
}
else
{
lean_inc(v_vs_852_);
lean_inc(v_ks_851_);
lean_dec(v_x_847_);
v___x_854_ = lean_box(0);
v_isShared_855_ = v_isSharedCheck_876_;
goto v_resetjp_853_;
}
v_resetjp_853_:
{
lean_object* v___x_856_; uint8_t v___x_857_; 
v___x_856_ = lean_array_get_size(v_ks_851_);
v___x_857_ = lean_nat_dec_lt(v_x_848_, v___x_856_);
if (v___x_857_ == 0)
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_861_; 
lean_dec(v_x_848_);
v___x_858_ = lean_array_push(v_ks_851_, v_x_849_);
v___x_859_ = lean_array_push(v_vs_852_, v_x_850_);
if (v_isShared_855_ == 0)
{
lean_ctor_set(v___x_854_, 1, v___x_859_);
lean_ctor_set(v___x_854_, 0, v___x_858_);
v___x_861_ = v___x_854_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v___x_858_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v___x_859_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
return v___x_861_;
}
}
else
{
lean_object* v_k_x27_863_; uint8_t v___x_864_; 
v_k_x27_863_ = lean_array_fget_borrowed(v_ks_851_, v_x_848_);
v___x_864_ = l_Lean_instBEqMVarId_beq(v_x_849_, v_k_x27_863_);
if (v___x_864_ == 0)
{
lean_object* v___x_866_; 
if (v_isShared_855_ == 0)
{
v___x_866_ = v___x_854_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v_ks_851_);
lean_ctor_set(v_reuseFailAlloc_870_, 1, v_vs_852_);
v___x_866_ = v_reuseFailAlloc_870_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_867_ = lean_unsigned_to_nat(1u);
v___x_868_ = lean_nat_add(v_x_848_, v___x_867_);
lean_dec(v_x_848_);
v_x_847_ = v___x_866_;
v_x_848_ = v___x_868_;
goto _start;
}
}
else
{
lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_874_; 
v___x_871_ = lean_array_fset(v_ks_851_, v_x_848_, v_x_849_);
v___x_872_ = lean_array_fset(v_vs_852_, v_x_848_, v_x_850_);
lean_dec(v_x_848_);
if (v_isShared_855_ == 0)
{
lean_ctor_set(v___x_854_, 1, v___x_872_);
lean_ctor_set(v___x_854_, 0, v___x_871_);
v___x_874_ = v___x_854_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_871_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v___x_872_);
v___x_874_ = v_reuseFailAlloc_875_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
return v___x_874_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12___redArg(lean_object* v_n_877_, lean_object* v_k_878_, lean_object* v_v_879_){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_880_ = lean_unsigned_to_nat(0u);
v___x_881_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17___redArg(v_n_877_, v___x_880_, v_k_878_, v_v_879_);
return v___x_881_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(lean_object* v_x_883_, size_t v_x_884_, size_t v_x_885_, lean_object* v_x_886_, lean_object* v_x_887_){
_start:
{
if (lean_ptr_tag(v_x_883_) == 0)
{
lean_object* v_es_888_; size_t v___x_889_; size_t v___x_890_; lean_object* v_j_891_; lean_object* v___x_892_; uint8_t v___x_893_; 
v_es_888_ = lean_ctor_get(v_x_883_, 0);
v___x_889_ = ((size_t)31ULL);
v___x_890_ = lean_usize_land(v_x_884_, v___x_889_);
v_j_891_ = lean_usize_to_nat(v___x_890_);
v___x_892_ = lean_array_get_size(v_es_888_);
v___x_893_ = lean_nat_dec_lt(v_j_891_, v___x_892_);
if (v___x_893_ == 0)
{
lean_dec(v_j_891_);
lean_dec(v_x_887_);
lean_dec(v_x_886_);
return v_x_883_;
}
else
{
lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_933_; 
lean_inc_ref(v_es_888_);
v_isSharedCheck_933_ = !lean_is_exclusive(v_x_883_);
if (v_isSharedCheck_933_ == 0)
{
lean_object* v_unused_934_; 
v_unused_934_ = lean_ctor_get(v_x_883_, 0);
lean_dec(v_unused_934_);
v___x_895_ = v_x_883_;
v_isShared_896_ = v_isSharedCheck_933_;
goto v_resetjp_894_;
}
else
{
lean_dec(v_x_883_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_933_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v_xs_897_; lean_object* v_v_898_; lean_object* v___x_899_; lean_object* v_xs_x27_900_; lean_object* v___y_902_; 
v_xs_897_ = lean_ensure_exclusive_array(v_es_888_);
v_v_898_ = lean_array_fget_borrowed(v_xs_897_, v_j_891_);
v___x_899_ = lean_box(0);
v_xs_x27_900_ = lean_array_fset_exclusive_no_dec(v_xs_897_, v_j_891_, v___x_899_);
switch(lean_obj_tag(v_v_898_))
{
case 0:
{
lean_object* v_key_907_; lean_object* v_val_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_918_; 
v_key_907_ = lean_ctor_get(v_v_898_, 0);
v_val_908_ = lean_ctor_get(v_v_898_, 1);
v_isSharedCheck_918_ = !lean_is_exclusive(v_v_898_);
if (v_isSharedCheck_918_ == 0)
{
v___x_910_ = v_v_898_;
v_isShared_911_ = v_isSharedCheck_918_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_val_908_);
lean_inc(v_key_907_);
lean_dec(v_v_898_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_918_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
uint8_t v___x_912_; 
v___x_912_ = l_Lean_instBEqMVarId_beq(v_x_886_, v_key_907_);
if (v___x_912_ == 0)
{
lean_object* v___x_913_; lean_object* v___x_914_; 
lean_del_object(v___x_910_);
v___x_913_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_907_, v_val_908_, v_x_886_, v_x_887_);
v___x_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_914_, 0, v___x_913_);
v___y_902_ = v___x_914_;
goto v___jp_901_;
}
else
{
lean_object* v___x_916_; 
lean_dec(v_val_908_);
lean_dec(v_key_907_);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 1, v_x_887_);
lean_ctor_set(v___x_910_, 0, v_x_886_);
v___x_916_ = v___x_910_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_x_886_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v_x_887_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
v___y_902_ = v___x_916_;
goto v___jp_901_;
}
}
}
}
case 1:
{
lean_object* v_node_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_931_; 
v_node_919_ = lean_ctor_get(v_v_898_, 0);
v_isSharedCheck_931_ = !lean_is_exclusive(v_v_898_);
if (v_isSharedCheck_931_ == 0)
{
v___x_921_ = v_v_898_;
v_isShared_922_ = v_isSharedCheck_931_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_node_919_);
lean_dec(v_v_898_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_931_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
size_t v___x_923_; size_t v___x_924_; size_t v___x_925_; size_t v___x_926_; lean_object* v___x_927_; lean_object* v___x_929_; 
v___x_923_ = ((size_t)5ULL);
v___x_924_ = lean_usize_shift_right(v_x_884_, v___x_923_);
v___x_925_ = ((size_t)1ULL);
v___x_926_ = lean_usize_add(v_x_885_, v___x_925_);
v___x_927_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_node_919_, v___x_924_, v___x_926_, v_x_886_, v_x_887_);
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 0, v___x_927_);
v___x_929_ = v___x_921_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___x_927_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
v___y_902_ = v___x_929_;
goto v___jp_901_;
}
}
}
case 2:
{
lean_object* v___x_932_; 
v___x_932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_932_, 0, v_x_886_);
lean_ctor_set(v___x_932_, 1, v_x_887_);
v___y_902_ = v___x_932_;
goto v___jp_901_;
}
default: LEAN_UNREACHABLE();
}
v___jp_901_:
{
lean_object* v___x_903_; lean_object* v___x_905_; 
v___x_903_ = lean_array_fset(v_xs_x27_900_, v_j_891_, v___y_902_);
lean_dec(v_j_891_);
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 0, v___x_903_);
v___x_905_ = v___x_895_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_906_; 
v_reuseFailAlloc_906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_906_, 0, v___x_903_);
v___x_905_ = v_reuseFailAlloc_906_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
return v___x_905_;
}
}
}
}
}
else
{
lean_object* v_ks_935_; lean_object* v_vs_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_954_; 
v_ks_935_ = lean_ctor_get(v_x_883_, 0);
v_vs_936_ = lean_ctor_get(v_x_883_, 1);
v_isSharedCheck_954_ = !lean_is_exclusive(v_x_883_);
if (v_isSharedCheck_954_ == 0)
{
v___x_938_ = v_x_883_;
v_isShared_939_ = v_isSharedCheck_954_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_vs_936_);
lean_inc(v_ks_935_);
lean_dec(v_x_883_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_954_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v___x_941_; 
if (v_isShared_939_ == 0)
{
v___x_941_ = v___x_938_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_ks_935_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v_vs_936_);
v___x_941_ = v_reuseFailAlloc_953_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
lean_object* v_newNode_942_; size_t v___x_943_; uint8_t v___x_944_; 
v_newNode_942_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12___redArg(v___x_941_, v_x_886_, v_x_887_);
v___x_943_ = ((size_t)7ULL);
v___x_944_ = lean_usize_dec_le(v___x_943_, v_x_885_);
if (v___x_944_ == 0)
{
lean_object* v___x_945_; lean_object* v___x_946_; uint8_t v___x_947_; 
v___x_945_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_942_);
v___x_946_ = lean_unsigned_to_nat(4u);
v___x_947_ = lean_nat_dec_lt(v___x_945_, v___x_946_);
lean_dec(v___x_945_);
if (v___x_947_ == 0)
{
lean_object* v_ks_948_; lean_object* v_vs_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
v_ks_948_ = lean_ctor_get(v_newNode_942_, 0);
lean_inc_ref(v_ks_948_);
v_vs_949_ = lean_ctor_get(v_newNode_942_, 1);
lean_inc_ref(v_vs_949_);
lean_dec_ref(v_newNode_942_);
v___x_950_ = lean_unsigned_to_nat(0u);
v___x_951_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0);
v___x_952_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg(v_x_885_, v_ks_948_, v_vs_949_, v___x_950_, v___x_951_);
lean_dec_ref(v_vs_949_);
lean_dec_ref(v_ks_948_);
return v___x_952_;
}
else
{
return v_newNode_942_;
}
}
else
{
return v_newNode_942_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg(size_t v_depth_955_, lean_object* v_keys_956_, lean_object* v_vals_957_, lean_object* v_i_958_, lean_object* v_entries_959_){
_start:
{
lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_960_ = lean_array_get_size(v_keys_956_);
v___x_961_ = lean_nat_dec_lt(v_i_958_, v___x_960_);
if (v___x_961_ == 0)
{
lean_dec(v_i_958_);
return v_entries_959_;
}
else
{
lean_object* v_k_962_; lean_object* v_v_963_; uint64_t v___x_964_; size_t v_h_965_; size_t v___x_966_; lean_object* v___x_967_; size_t v___x_968_; size_t v___x_969_; size_t v___x_970_; size_t v_h_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v_k_962_ = lean_array_fget_borrowed(v_keys_956_, v_i_958_);
v_v_963_ = lean_array_fget_borrowed(v_vals_957_, v_i_958_);
v___x_964_ = l_Lean_instHashableMVarId_hash(v_k_962_);
v_h_965_ = lean_uint64_to_usize(v___x_964_);
v___x_966_ = ((size_t)5ULL);
v___x_967_ = lean_unsigned_to_nat(1u);
v___x_968_ = ((size_t)1ULL);
v___x_969_ = lean_usize_sub(v_depth_955_, v___x_968_);
v___x_970_ = lean_usize_mul(v___x_966_, v___x_969_);
v_h_971_ = lean_usize_shift_right(v_h_965_, v___x_970_);
v___x_972_ = lean_nat_add(v_i_958_, v___x_967_);
lean_dec(v_i_958_);
lean_inc(v_v_963_);
lean_inc(v_k_962_);
v___x_973_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_entries_959_, v_h_971_, v_depth_955_, v_k_962_, v_v_963_);
v_i_958_ = v___x_972_;
v_entries_959_ = v___x_973_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg___boxed(lean_object* v_depth_975_, lean_object* v_keys_976_, lean_object* v_vals_977_, lean_object* v_i_978_, lean_object* v_entries_979_){
_start:
{
size_t v_depth_boxed_980_; lean_object* v_res_981_; 
v_depth_boxed_980_ = lean_unbox_usize(v_depth_975_);
lean_dec(v_depth_975_);
v_res_981_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg(v_depth_boxed_980_, v_keys_976_, v_vals_977_, v_i_978_, v_entries_979_);
lean_dec_ref(v_vals_977_);
lean_dec_ref(v_keys_976_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_x_982_, lean_object* v_x_983_, lean_object* v_x_984_, lean_object* v_x_985_, lean_object* v_x_986_){
_start:
{
size_t v_x_20529__boxed_987_; size_t v_x_20530__boxed_988_; lean_object* v_res_989_; 
v_x_20529__boxed_987_ = lean_unbox_usize(v_x_983_);
lean_dec(v_x_983_);
v_x_20530__boxed_988_ = lean_unbox_usize(v_x_984_);
lean_dec(v_x_984_);
v_res_989_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_x_982_, v_x_20529__boxed_987_, v_x_20530__boxed_988_, v_x_985_, v_x_986_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2___redArg(lean_object* v_x_990_, lean_object* v_x_991_, lean_object* v_x_992_){
_start:
{
uint64_t v___x_993_; size_t v___x_994_; size_t v___x_995_; lean_object* v___x_996_; 
v___x_993_ = l_Lean_instHashableMVarId_hash(v_x_991_);
v___x_994_ = lean_uint64_to_usize(v___x_993_);
v___x_995_ = ((size_t)1ULL);
v___x_996_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_x_990_, v___x_994_, v___x_995_, v_x_991_, v_x_992_);
return v___x_996_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(lean_object* v_mvarId_997_, lean_object* v_val_998_, lean_object* v___y_999_){
_start:
{
lean_object* v___x_1001_; lean_object* v_mctx_1002_; lean_object* v_cache_1003_; lean_object* v_zetaDeltaFVarIds_1004_; lean_object* v_postponed_1005_; lean_object* v_diag_1006_; lean_object* v___x_1008_; uint8_t v_isShared_1009_; uint8_t v_isSharedCheck_1035_; 
v___x_1001_ = lean_st_ref_take(v___y_999_);
v_mctx_1002_ = lean_ctor_get(v___x_1001_, 0);
v_cache_1003_ = lean_ctor_get(v___x_1001_, 1);
v_zetaDeltaFVarIds_1004_ = lean_ctor_get(v___x_1001_, 2);
v_postponed_1005_ = lean_ctor_get(v___x_1001_, 3);
v_diag_1006_ = lean_ctor_get(v___x_1001_, 4);
v_isSharedCheck_1035_ = !lean_is_exclusive(v___x_1001_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1008_ = v___x_1001_;
v_isShared_1009_ = v_isSharedCheck_1035_;
goto v_resetjp_1007_;
}
else
{
lean_inc(v_diag_1006_);
lean_inc(v_postponed_1005_);
lean_inc(v_zetaDeltaFVarIds_1004_);
lean_inc(v_cache_1003_);
lean_inc(v_mctx_1002_);
lean_dec(v___x_1001_);
v___x_1008_ = lean_box(0);
v_isShared_1009_ = v_isSharedCheck_1035_;
goto v_resetjp_1007_;
}
v_resetjp_1007_:
{
lean_object* v_depth_1010_; lean_object* v_levelAssignDepth_1011_; lean_object* v_lmvarCounter_1012_; lean_object* v_mvarCounter_1013_; lean_object* v_lDecls_1014_; lean_object* v_decls_1015_; lean_object* v_userNames_1016_; lean_object* v_lAssignment_1017_; lean_object* v_eAssignment_1018_; lean_object* v_dAssignment_1019_; lean_object* v_instanceTypedMVars_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1034_; 
v_depth_1010_ = lean_ctor_get(v_mctx_1002_, 0);
v_levelAssignDepth_1011_ = lean_ctor_get(v_mctx_1002_, 1);
v_lmvarCounter_1012_ = lean_ctor_get(v_mctx_1002_, 2);
v_mvarCounter_1013_ = lean_ctor_get(v_mctx_1002_, 3);
v_lDecls_1014_ = lean_ctor_get(v_mctx_1002_, 4);
v_decls_1015_ = lean_ctor_get(v_mctx_1002_, 5);
v_userNames_1016_ = lean_ctor_get(v_mctx_1002_, 6);
v_lAssignment_1017_ = lean_ctor_get(v_mctx_1002_, 7);
v_eAssignment_1018_ = lean_ctor_get(v_mctx_1002_, 8);
v_dAssignment_1019_ = lean_ctor_get(v_mctx_1002_, 9);
v_instanceTypedMVars_1020_ = lean_ctor_get(v_mctx_1002_, 10);
v_isSharedCheck_1034_ = !lean_is_exclusive(v_mctx_1002_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1022_ = v_mctx_1002_;
v_isShared_1023_ = v_isSharedCheck_1034_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_instanceTypedMVars_1020_);
lean_inc(v_dAssignment_1019_);
lean_inc(v_eAssignment_1018_);
lean_inc(v_lAssignment_1017_);
lean_inc(v_userNames_1016_);
lean_inc(v_decls_1015_);
lean_inc(v_lDecls_1014_);
lean_inc(v_mvarCounter_1013_);
lean_inc(v_lmvarCounter_1012_);
lean_inc(v_levelAssignDepth_1011_);
lean_inc(v_depth_1010_);
lean_dec(v_mctx_1002_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1034_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1027_; 
v___x_1024_ = lean_box(0);
v___x_1025_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2___redArg(v_eAssignment_1018_, v_mvarId_997_, v_val_998_);
if (v_isShared_1023_ == 0)
{
lean_ctor_set(v___x_1022_, 8, v___x_1025_);
v___x_1027_ = v___x_1022_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_depth_1010_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_levelAssignDepth_1011_);
lean_ctor_set(v_reuseFailAlloc_1033_, 2, v_lmvarCounter_1012_);
lean_ctor_set(v_reuseFailAlloc_1033_, 3, v_mvarCounter_1013_);
lean_ctor_set(v_reuseFailAlloc_1033_, 4, v_lDecls_1014_);
lean_ctor_set(v_reuseFailAlloc_1033_, 5, v_decls_1015_);
lean_ctor_set(v_reuseFailAlloc_1033_, 6, v_userNames_1016_);
lean_ctor_set(v_reuseFailAlloc_1033_, 7, v_lAssignment_1017_);
lean_ctor_set(v_reuseFailAlloc_1033_, 8, v___x_1025_);
lean_ctor_set(v_reuseFailAlloc_1033_, 9, v_dAssignment_1019_);
lean_ctor_set(v_reuseFailAlloc_1033_, 10, v_instanceTypedMVars_1020_);
v___x_1027_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
lean_object* v___x_1029_; 
if (v_isShared_1009_ == 0)
{
lean_ctor_set(v___x_1008_, 0, v___x_1027_);
v___x_1029_ = v___x_1008_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v___x_1027_);
lean_ctor_set(v_reuseFailAlloc_1032_, 1, v_cache_1003_);
lean_ctor_set(v_reuseFailAlloc_1032_, 2, v_zetaDeltaFVarIds_1004_);
lean_ctor_set(v_reuseFailAlloc_1032_, 3, v_postponed_1005_);
lean_ctor_set(v_reuseFailAlloc_1032_, 4, v_diag_1006_);
v___x_1029_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
lean_object* v___x_1030_; uint8_t v_tag_1031_; 
v___x_1030_ = lean_st_ref_put(v___y_999_, v___x_1029_);
v_tag_1031_ = 0;
struct lean_results_1 _res = {v___x_1024_, v_tag_1031_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg___boxed(lean_object* v_mvarId_1036_, lean_object* v_val_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(v_mvarId_1036_, v_val_1037_, v___y_1038_);
v_res_1040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1040_, 0, _res.v0);
}
lean_dec(v___y_1038_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1(lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_){
_start:
{
if (!lean_is_scalar(v_a_1042_))
{
lean_object* v_head_1045_; lean_object* v_tail_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1056_; 
v_head_1045_ = lean_ctor_get(v_a_1042_, 0);
v_tail_1046_ = lean_ctor_get(v_a_1042_, 1);
v_isSharedCheck_1056_ = !lean_is_exclusive(v_a_1042_);
if (v_isSharedCheck_1056_ == 0)
{
v___x_1048_ = v_a_1042_;
v_isShared_1049_ = v_isSharedCheck_1056_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_tail_1046_);
lean_inc(v_head_1045_);
lean_dec(v_a_1042_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1056_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v_toGoalState_1050_; lean_object* v___x_1051_; lean_object* v___x_1053_; 
v_toGoalState_1050_ = lean_ctor_get(v_a_1041_, 0);
lean_inc_ref(v_toGoalState_1050_);
v___x_1051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1051_, 0, v_toGoalState_1050_);
lean_ctor_set(v___x_1051_, 1, v_head_1045_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 1, v_a_1043_);
lean_ctor_set(v___x_1048_, 0, v___x_1051_);
v___x_1053_ = v___x_1048_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v___x_1051_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v_a_1043_);
v___x_1053_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
v_a_1042_ = v_tail_1046_;
v_a_1043_ = v___x_1053_;
goto _start;
}
}
}
else
{
lean_object* v___x_1044_; 
v___x_1044_ = l_List_reverse___redArg(v_a_1043_);
return v___x_1044_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1___boxed(lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1(v_a_1057_, v_a_1058_, v_a_1059_);
lean_dec_ref(v_a_1057_);
return v_res_1060_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1(void){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1062_ = ((lean_object*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__0));
v___x_1063_ = l_Lean_stringToMessageData(v___x_1062_);
return v___x_1063_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3(void){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = ((lean_object*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__2));
v___x_1066_ = l_Lean_stringToMessageData(v___x_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Grind_refineRawTerm(lean_object* v_e_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_){
_start:
{
lean_object* v___y_1077_; uint8_t v___y_1078_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_getMainGoal___redArg(v_a_1069_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
lean_object* v___y_1079_; uint8_t v___y_1080_; 
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_rawStxParser(v_e_1067_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
v___y_1079_ = _res.v0;
v___y_1080_ = _res.v1;
}
if (v___y_1080_ == 0)
{
lean_object* v___x_1081_; uint8_t v_transparency_1082_; lean_object* v___x_1083_; lean_object* v___f_1084_; lean_object* v___y_1085_; uint8_t v___y_1086_; 
v___x_1081_ = l_Lean_Meta_Context_config(v_a_1072_);
v_transparency_1082_ = lean_ctor_get_uint8(v___x_1081_, 9);
lean_dec_ref(v___x_1081_);
v___x_1083_ = lean_box(v_transparency_1082_);
lean_inc(v___y_1077_);
v___f_1084_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1___boxed), 10, 3);
lean_closure_set(v___f_1084_, 0, v___y_1077_);
lean_closure_set(v___f_1084_, 1, v___y_1079_);
lean_closure_set(v___f_1084_, 2, v___x_1083_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_liftSymM___redArg(v___f_1084_, v_a_1068_, v_a_1069_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
v___y_1085_ = _res.v0;
v___y_1086_ = _res.v1;
}
if (v___y_1086_ == 0)
{
lean_object* v_expr_1087_; lean_object* v_holes_1088_; lean_object* v_tacHoles_1089_; lean_object* v___y_1091_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1101_; uint8_t v___y_1102_; 
v_expr_1087_ = lean_ctor_get(v___y_1085_, 0);
lean_inc_ref(v_expr_1087_);
v_holes_1088_ = lean_ctor_get(v___y_1085_, 1);
lean_inc_ref(v_holes_1088_);
v_tacHoles_1089_ = lean_ctor_get(v___y_1085_, 2);
lean_inc_ref(v_tacHoles_1089_);
lean_dec(v___y_1085_);
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_runTacHoles(v_tacHoles_1089_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
v___y_1101_ = _res.v0;
v___y_1102_ = _res.v1;
}
lean_dec_ref(v_tacHoles_1089_);
if (v___y_1102_ == 0)
{
lean_object* v___x_1103_; 
lean_dec(v___y_1101_);
lean_inc_ref(v_expr_1087_);
v___x_1103_ = lean_infer_type(v_expr_1087_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
if (lean_ptr_tag(v___x_1103_) == 0)
{
lean_object* v_a_1104_; lean_object* v_mvarId_1105_; lean_object* v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v___y_1126_; uint8_t v___y_1127_; 
v_a_1104_ = lean_ctor_get(v___x_1103_, 0);
lean_inc(v_a_1104_);
lean_dec_ref_known(v___x_1103_, 1);
v_mvarId_1105_ = lean_ctor_get(v___y_1077_, 1);
lean_inc(v_mvarId_1105_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1105_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
v___y_1126_ = _res.v0;
v___y_1127_ = _res.v1;
}
if (v___y_1127_ == 0)
{
lean_object* v___y_1128_; uint8_t v___y_1129_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_1104_, v___y_1126_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
v___y_1128_ = _res.v0;
v___y_1129_ = _res.v1;
}
if (v___y_1129_ == 0)
{
uint8_t v___x_1130_; 
v___x_1130_ = lean_unbox(v___y_1128_);
lean_dec(v___y_1128_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1152_; 
lean_inc(v_mvarId_1105_);
lean_dec_ref(v_holes_1088_);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___y_1077_);
if (v_isSharedCheck_1152_ == 0)
{
lean_object* v_unused_1153_; lean_object* v_unused_1154_; 
v_unused_1153_ = lean_ctor_get(v___y_1077_, 1);
lean_dec(v_unused_1153_);
v_unused_1154_ = lean_ctor_get(v___y_1077_, 0);
lean_dec(v_unused_1154_);
v___x_1132_ = v___y_1077_;
v_isShared_1133_ = v_isSharedCheck_1152_;
goto v_resetjp_1131_;
}
else
{
lean_dec(v___y_1077_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1152_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v___x_1134_; 
v___x_1134_ = lean_infer_type(v_expr_1087_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
if (lean_ptr_tag(v___x_1134_) == 0)
{
lean_object* v_a_1135_; lean_object* v___y_1136_; uint8_t v___y_1137_; 
v_a_1135_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_a_1135_);
lean_dec_ref_known(v___x_1134_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1105_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
v___y_1136_ = _res.v0;
v___y_1137_ = _res.v1;
}
if (v___y_1137_ == 0)
{
lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1141_; 
v___x_1138_ = lean_obj_once(&l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1, &l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1_once, _init_l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1);
v___x_1139_ = l_Lean_indentExpr(v_a_1135_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set_tag(v___x_1132_, 8);
lean_ctor_set(v___x_1132_, 1, v___x_1139_);
lean_ctor_set(v___x_1132_, 0, v___x_1138_);
v___x_1141_ = v___x_1132_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1148_; 
v_reuseFailAlloc_1148_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1148_, 0, v___x_1138_);
lean_ctor_set(v_reuseFailAlloc_1148_, 1, v___x_1139_);
v___x_1141_ = v_reuseFailAlloc_1148_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1142_ = lean_obj_once(&l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3, &l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3_once, _init_l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3);
v___x_1143_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1141_);
lean_ctor_set(v___x_1143_, 1, v___x_1142_);
v___x_1144_ = l_Lean_indentExpr(v___y_1136_);
v___x_1145_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1143_);
lean_ctor_set(v___x_1145_, 1, v___x_1144_);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(v___x_1145_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_);
}
}
else
{
uint8_t v_tag_1149_; 
lean_dec(v_a_1135_);
lean_del_object(v___x_1132_);
v_tag_1149_ = 1;
struct lean_results_1 _res = {v___y_1136_, v_tag_1149_};
return _res;
}
}
else
{
lean_object* v_a_1150_; uint8_t v_tag_1151_; 
lean_del_object(v___x_1132_);
lean_dec(v_mvarId_1105_);
v_a_1150_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_a_1150_);
lean_dec_ref_known(v___x_1134_, 1);
v_tag_1151_ = 1;
struct lean_results_1 _res = {v_a_1150_, v_tag_1151_};
return _res;
}
}
}
else
{
v___y_1107_ = v_a_1068_;
v___y_1108_ = v_a_1069_;
v___y_1109_ = v_a_1070_;
v___y_1110_ = v_a_1071_;
v___y_1111_ = v_a_1072_;
v___y_1112_ = v_a_1073_;
v___y_1113_ = v_a_1074_;
v___y_1114_ = v_a_1075_;
goto v___jp_1106_;
}
}
else
{
uint8_t v_tag_1155_; 
lean_dec_ref(v_holes_1088_);
lean_dec_ref(v_expr_1087_);
lean_dec(v___y_1077_);
v_tag_1155_ = 1;
struct lean_results_1 _res = {v___y_1128_, v_tag_1155_};
return _res;
}
}
else
{
uint8_t v_tag_1156_; 
lean_dec(v_a_1104_);
lean_dec_ref(v_holes_1088_);
lean_dec_ref(v_expr_1087_);
lean_dec(v___y_1077_);
v_tag_1156_ = 1;
struct lean_results_1 _res = {v___y_1126_, v_tag_1156_};
return _res;
}
v___jp_1106_:
{
lean_object* v___y_1115_; uint8_t v___y_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; uint8_t v___x_1119_; 
lean_inc(v_mvarId_1105_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(v_mvarId_1105_, v_expr_1087_, v___y_1112_);
v___y_1115_ = _res.v0;
v___y_1116_ = _res.v1;
}
lean_dec(v___y_1115_);
v___x_1117_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1113_);
v___x_1118_ = l_Lean_Meta_Sym_sym_debug;
v___x_1119_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3(v___x_1117_, v___x_1118_);
lean_dec_ref(v___x_1117_);
if (v___x_1119_ == 0)
{
v___y_1091_ = v___y_1108_;
v___y_1092_ = v___y_1111_;
v___y_1093_ = v___y_1112_;
v___y_1094_ = v___y_1113_;
v___y_1095_ = v___y_1114_;
goto v___jp_1090_;
}
else
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___f_1123_; lean_object* v___y_1124_; uint8_t v___y_1125_; 
v___x_1120_ = lean_unsigned_to_nat(0u);
v___x_1121_ = lean_array_get_size(v_holes_1088_);
v___x_1122_ = lean_box(v___x_1119_);
lean_inc_ref(v_holes_1088_);
v___f_1123_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2___boxed), 11, 4);
lean_closure_set(v___f_1123_, 0, v___x_1120_);
lean_closure_set(v___f_1123_, 1, v___x_1121_);
lean_closure_set(v___f_1123_, 2, v___x_1122_);
lean_closure_set(v___f_1123_, 3, v_holes_1088_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_liftSymM___redArg(v___f_1123_, v___y_1107_, v___y_1108_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
v___y_1124_ = _res.v0;
v___y_1125_ = _res.v1;
}
if (v___y_1125_ == 0)
{
lean_dec(v___y_1124_);
v___y_1091_ = v___y_1108_;
v___y_1092_ = v___y_1111_;
v___y_1093_ = v___y_1112_;
v___y_1094_ = v___y_1113_;
v___y_1095_ = v___y_1114_;
goto v___jp_1090_;
}
else
{
lean_dec_ref(v_holes_1088_);
lean_dec(v___y_1077_);
struct lean_results_1 _res = {v___y_1124_, v___y_1125_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1157_; uint8_t v_tag_1158_; 
lean_dec_ref(v_holes_1088_);
lean_dec_ref(v_expr_1087_);
lean_dec(v___y_1077_);
v_a_1157_ = lean_ctor_get(v___x_1103_, 0);
lean_inc(v_a_1157_);
lean_dec_ref_known(v___x_1103_, 1);
v_tag_1158_ = 1;
struct lean_results_1 _res = {v_a_1157_, v_tag_1158_};
return _res;
}
}
else
{
lean_dec_ref(v_holes_1088_);
lean_dec_ref(v_expr_1087_);
lean_dec(v___y_1077_);
struct lean_results_1 _res = {v___y_1101_, v___y_1102_};
return _res;
}
v___jp_1090_:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1096_ = lean_array_to_list(v_holes_1088_);
v___x_1097_ = lean_box(0);
v___x_1098_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1(v___y_1077_, v___x_1096_, v___x_1097_);
lean_dec(v___y_1077_);
return l_Lean_Elab_Tactic_Grind_replaceMainGoal___redArg(v___x_1098_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
}
}
else
{
uint8_t v_tag_1159_; 
lean_dec(v___y_1077_);
v_tag_1159_ = 1;
struct lean_results_1 _res = {v___y_1085_, v_tag_1159_};
return _res;
}
}
else
{
uint8_t v_tag_1160_; 
lean_dec(v___y_1077_);
v_tag_1160_ = 1;
struct lean_results_1 _res = {v___y_1079_, v_tag_1160_};
return _res;
}
}
else
{
uint8_t v_tag_1161_; 
v_tag_1161_ = 1;
struct lean_results_1 _res = {v___y_1077_, v_tag_1161_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___boxed(lean_object* v_e_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_){
_start:
{
lean_object* v_res_1172_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Grind_refineRawTerm(v_e_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_);
v_res_1172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1172_, 0, _res.v0);
}
lean_dec(v_a_1170_);
lean_dec_ref(v_a_1169_);
lean_dec(v_a_1168_);
lean_dec_ref(v_a_1167_);
lean_dec(v_a_1166_);
lean_dec_ref(v_a_1165_);
lean_dec(v_a_1164_);
lean_dec_ref(v_a_1163_);
lean_dec(v_e_1162_);
return v_res_1172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2(lean_object* v_mvarId_1173_, lean_object* v_val_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(v_mvarId_1173_, v_val_1174_, v___y_1180_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___boxed(lean_object* v_mvarId_1186_, lean_object* v_val_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_){
_start:
{
lean_object* v_res_1197_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2(v_mvarId_1186_, v_val_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_);
v_res_1197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1197_, 0, _res.v0);
}
lean_dec(v___y_1195_);
lean_dec_ref(v___y_1194_);
lean_dec(v___y_1193_);
lean_dec_ref(v___y_1192_);
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
return v_res_1197_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6(lean_object* v_00_u03b1_1198_, lean_object* v_msg_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(v_msg_1199_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___boxed(lean_object* v_00_u03b1_1209_, lean_object* v_msg_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v_res_1218_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6(v_00_u03b1_1209_, v_msg_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
v_res_1218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1218_, 0, _res.v0);
}
lean_dec(v___y_1216_);
lean_dec_ref(v___y_1215_);
lean_dec(v___y_1214_);
lean_dec_ref(v___y_1213_);
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
return v_res_1218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9(lean_object* v_00_u03b1_1219_, lean_object* v_msg_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(v_msg_1220_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___boxed(lean_object* v_00_u03b1_1232_, lean_object* v_msg_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v_res_1243_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9(v_00_u03b1_1232_, v_msg_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_);
v_res_1243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1243_, 0, _res.v0);
}
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2(lean_object* v_00_u03b2_1244_, lean_object* v_x_1245_, lean_object* v_x_1246_, lean_object* v_x_1247_){
_start:
{
lean_object* v___x_1248_; 
v___x_1248_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2___redArg(v_x_1245_, v_x_1246_, v_x_1247_);
return v___x_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5(lean_object* v_00_u03b2_1249_, lean_object* v_x_1250_, size_t v_x_1251_, size_t v_x_1252_, lean_object* v_x_1253_, lean_object* v_x_1254_){
_start:
{
lean_object* v___x_1255_; 
v___x_1255_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_x_1250_, v_x_1251_, v_x_1252_, v_x_1253_, v_x_1254_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1256_, lean_object* v_x_1257_, lean_object* v_x_1258_, lean_object* v_x_1259_, lean_object* v_x_1260_, lean_object* v_x_1261_){
_start:
{
size_t v_x_21087__boxed_1262_; size_t v_x_21088__boxed_1263_; lean_object* v_res_1264_; 
v_x_21087__boxed_1262_ = lean_unbox_usize(v_x_1258_);
lean_dec(v_x_1258_);
v_x_21088__boxed_1263_ = lean_unbox_usize(v_x_1259_);
lean_dec(v_x_1259_);
v_res_1264_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5(v_00_u03b2_1256_, v_x_1257_, v_x_21087__boxed_1262_, v_x_21088__boxed_1263_, v_x_1260_, v_x_1261_);
return v_res_1264_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12(lean_object* v_00_u03b2_1265_, lean_object* v_n_1266_, lean_object* v_k_1267_, lean_object* v_v_1268_){
_start:
{
lean_object* v___x_1269_; 
v___x_1269_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12___redArg(v_n_1266_, v_k_1267_, v_v_1268_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13(lean_object* v_00_u03b2_1270_, size_t v_depth_1271_, lean_object* v_keys_1272_, lean_object* v_vals_1273_, lean_object* v_heq_1274_, lean_object* v_i_1275_, lean_object* v_entries_1276_){
_start:
{
lean_object* v___x_1277_; 
v___x_1277_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg(v_depth_1271_, v_keys_1272_, v_vals_1273_, v_i_1275_, v_entries_1276_);
return v___x_1277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___boxed(lean_object* v_00_u03b2_1278_, lean_object* v_depth_1279_, lean_object* v_keys_1280_, lean_object* v_vals_1281_, lean_object* v_heq_1282_, lean_object* v_i_1283_, lean_object* v_entries_1284_){
_start:
{
size_t v_depth_boxed_1285_; lean_object* v_res_1286_; 
v_depth_boxed_1285_ = lean_unbox_usize(v_depth_1279_);
lean_dec(v_depth_1279_);
v_res_1286_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13(v_00_u03b2_1278_, v_depth_boxed_1285_, v_keys_1280_, v_vals_1281_, v_heq_1282_, v_i_1283_, v_entries_1284_);
lean_dec_ref(v_vals_1281_);
lean_dec_ref(v_keys_1280_);
return v_res_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17(lean_object* v_00_u03b2_1287_, lean_object* v_x_1288_, lean_object* v_x_1289_, lean_object* v_x_1290_, lean_object* v_x_1291_){
_start:
{
lean_object* v___x_1292_; 
v___x_1292_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17___redArg(v_x_1288_, v_x_1289_, v_x_1290_, v_x_1291_);
return v___x_1292_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_RawTerm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Grind_RawRefine(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Grind_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Grind_RawRefine(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Grind_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_RawTerm(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Grind_RawRefine(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Grind_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_RawTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Grind_RawRefine(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Grind_RawRefine(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Grind_RawRefine(builtin);
}
#ifdef __cplusplus
}
#endif
