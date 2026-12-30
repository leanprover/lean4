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
lean_object* l_Lean_Meta_Sym_preprocessExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Expr_checkMaxShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_MVarId_checkMaxShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Grind_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_RawTerm_rawStxParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Grind_liftSymM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Elab_Tactic_Grind_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_RawTerm_runTacHoles(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_Sym_sym_debug;
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 45, .m_data = "refine raw⟦⟧ hole: the local context has gaps"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 17, .m_data = "refine raw⟦⟧ hole"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(lean_object* v_mvarId_1_, lean_object* v_x_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1_, v_x_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_);
if (lean_ptr_tag(v___x_8_) == 0)
{
lean_object* v_a_9_; lean_object* v___x_11_; uint8_t v_isShared_12_; uint8_t v_isSharedCheck_16_; 
v_a_9_ = lean_ctor_get(v___x_8_, 0);
v_isSharedCheck_16_ = !lean_is_exclusive(v___x_8_);
if (v_isSharedCheck_16_ == 0)
{
v___x_11_ = v___x_8_;
v_isShared_12_ = v_isSharedCheck_16_;
goto v_resetjp_10_;
}
else
{
lean_inc(v_a_9_);
lean_dec(v___x_8_);
v___x_11_ = lean_box(0);
v_isShared_12_ = v_isSharedCheck_16_;
goto v_resetjp_10_;
}
v_resetjp_10_:
{
lean_object* v___x_14_; 
if (v_isShared_12_ == 0)
{
v___x_14_ = v___x_11_;
goto v_reusejp_13_;
}
else
{
lean_object* v_reuseFailAlloc_15_; 
v_reuseFailAlloc_15_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_15_, 0, v_a_9_);
v___x_14_ = v_reuseFailAlloc_15_;
goto v_reusejp_13_;
}
v_reusejp_13_:
{
return v___x_14_;
}
}
}
else
{
lean_object* v_a_17_; lean_object* v___x_19_; uint8_t v_isShared_20_; uint8_t v_isSharedCheck_24_; 
v_a_17_ = lean_ctor_get(v___x_8_, 0);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_8_);
if (v_isSharedCheck_24_ == 0)
{
v___x_19_ = v___x_8_;
v_isShared_20_ = v_isSharedCheck_24_;
goto v_resetjp_18_;
}
else
{
lean_inc(v_a_17_);
lean_dec(v___x_8_);
v___x_19_ = lean_box(0);
v_isShared_20_ = v_isSharedCheck_24_;
goto v_resetjp_18_;
}
v_resetjp_18_:
{
lean_object* v___x_22_; 
if (v_isShared_20_ == 0)
{
v___x_22_ = v___x_19_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_a_17_);
v___x_22_ = v_reuseFailAlloc_23_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
return v___x_22_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg___boxed(lean_object* v_mvarId_25_, lean_object* v_x_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(v_mvarId_25_, v_x_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0(lean_object* v_00_u03b1_33_, lean_object* v_mvarId_34_, lean_object* v_x_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(v_mvarId_34_, v_x_35_, v___y_36_, v___y_37_, v___y_38_, v___y_39_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___boxed(lean_object* v_00_u03b1_42_, lean_object* v_mvarId_43_, lean_object* v_x_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0(v_00_u03b1_42_, v_mvarId_43_, v_x_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_);
lean_dec(v___y_48_);
lean_dec_ref(v___y_47_);
lean_dec(v___y_46_);
lean_dec_ref(v___y_45_);
return v_res_50_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3(lean_object* v_opts_51_, lean_object* v_opt_52_){
_start:
{
lean_object* v_name_53_; lean_object* v_defValue_54_; lean_object* v_map_55_; lean_object* v___x_56_; 
v_name_53_ = lean_ctor_get(v_opt_52_, 0);
v_defValue_54_ = lean_ctor_get(v_opt_52_, 1);
v_map_55_ = lean_ctor_get(v_opts_51_, 0);
v___x_56_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_55_, v_name_53_);
if (!lean_is_scalar(v___x_56_))
{
lean_object* v_val_58_; 
v_val_58_ = lean_ctor_get(v___x_56_, 0);
lean_inc(v_val_58_);
lean_dec_ref_known(v___x_56_, 1);
if (lean_obj_tag(v_val_58_) == 1)
{
uint8_t v_v_59_; 
v_v_59_ = lean_ctor_get_uint8(v_val_58_, 0);
lean_dec_ref_known(v_val_58_, 0);
return v_v_59_;
}
else
{
uint8_t v___x_60_; 
lean_dec(v_val_58_);
v___x_60_ = lean_unbox(v_defValue_54_);
return v___x_60_;
}
}
else
{
uint8_t v___x_57_; 
v___x_57_ = lean_unbox(v_defValue_54_);
return v___x_57_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3___boxed(lean_object* v_opts_61_, lean_object* v_opt_62_){
_start:
{
uint8_t v_res_63_; lean_object* v_r_64_; 
v_res_63_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3(v_opts_61_, v_opt_62_);
lean_dec_ref(v_opt_62_);
lean_dec_ref(v_opts_61_);
v_r_64_ = lean_box(v_res_63_);
return v_r_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0(lean_object* v_x_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v___x_73_; 
lean_inc(v___y_67_);
lean_inc_ref(v___y_66_);
v___x_73_ = lean_apply_7(v_x_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, lean_box(0));
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0___boxed(lean_object* v_x_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0(v_x_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_);
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(lean_object* v_mvarId_83_, lean_object* v_x_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v___f_92_; lean_object* v___x_93_; 
lean_inc(v___y_86_);
lean_inc_ref(v___y_85_);
v___f_92_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_92_, 0, v_x_84_);
lean_closure_set(v___f_92_, 1, v___y_85_);
lean_closure_set(v___f_92_, 2, v___y_86_);
v___x_93_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_83_, v___f_92_, v___y_87_, v___y_88_, v___y_89_, v___y_90_);
if (lean_ptr_tag(v___x_93_) == 0)
{
return v___x_93_;
}
else
{
lean_object* v_a_94_; lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_101_; 
v_a_94_ = lean_ctor_get(v___x_93_, 0);
v_isSharedCheck_101_ = !lean_is_exclusive(v___x_93_);
if (v_isSharedCheck_101_ == 0)
{
v___x_96_ = v___x_93_;
v_isShared_97_ = v_isSharedCheck_101_;
goto v_resetjp_95_;
}
else
{
lean_inc(v_a_94_);
lean_dec(v___x_93_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_101_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v___x_99_; 
if (v_isShared_97_ == 0)
{
v___x_99_ = v___x_96_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_a_94_);
v___x_99_ = v_reuseFailAlloc_100_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
return v___x_99_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg___boxed(lean_object* v_mvarId_102_, lean_object* v_x_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(v_mvarId_102_, v_x_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7(lean_object* v_00_u03b1_112_, lean_object* v_mvarId_113_, lean_object* v_x_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(v_mvarId_113_, v_x_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___boxed(lean_object* v_00_u03b1_123_, lean_object* v_mvarId_124_, lean_object* v_x_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7(v_00_u03b1_123_, v_mvarId_124_, v_x_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_);
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0(lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v_e_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = l_Lean_Meta_Sym_preprocessExpr(v_e_136_, v___y_134_, v___y_135_, v___y_137_, v___y_138_, v___y_139_, v___y_140_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0___boxed(lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v_e_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0(v___y_143_, v___y_144_, v_e_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_);
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1(lean_object* v_a_152_, lean_object* v_a_153_, uint8_t v_transparency_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_){
_start:
{
lean_object* v___y_163_; lean_object* v_mvarId_180_; lean_object* v___x_181_; uint8_t v_transparency_182_; lean_object* v___f_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v_mvarId_180_ = lean_ctor_get(v_a_152_, 1);
lean_inc(v_mvarId_180_);
lean_dec_ref(v_a_152_);
v___x_181_ = l_Lean_Meta_Context_config(v___y_157_);
v_transparency_182_ = lean_ctor_get_uint8(v___x_181_, 9);
lean_dec_ref(v___x_181_);
lean_inc(v___y_156_);
lean_inc_ref(v___y_155_);
v___f_183_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__0___boxed), 8, 2);
lean_closure_set(v___f_183_, 0, v___y_155_);
lean_closure_set(v___f_183_, 1, v___y_156_);
v___x_184_ = lean_apply_1(v_a_153_, v___f_183_);
v___x_185_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_182_, v_transparency_154_);
if (v___x_185_ == 0)
{
lean_object* v_keyedConfig_186_; uint8_t v_trackZetaDelta_187_; lean_object* v_zetaDeltaSet_188_; lean_object* v_lctx_189_; lean_object* v_localInstances_190_; lean_object* v_defEqCtx_x3f_191_; lean_object* v_synthPendingDepth_192_; lean_object* v_customCanUnfoldPredicate_x3f_193_; uint8_t v_univApprox_194_; uint8_t v_inTypeClassResolution_195_; uint8_t v_cacheInferType_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v_keyedConfig_186_ = lean_ctor_get(v___y_157_, 0);
v_trackZetaDelta_187_ = lean_ctor_get_uint8(v___y_157_, sizeof(void*)*7);
v_zetaDeltaSet_188_ = lean_ctor_get(v___y_157_, 1);
v_lctx_189_ = lean_ctor_get(v___y_157_, 2);
v_localInstances_190_ = lean_ctor_get(v___y_157_, 3);
v_defEqCtx_x3f_191_ = lean_ctor_get(v___y_157_, 4);
v_synthPendingDepth_192_ = lean_ctor_get(v___y_157_, 5);
v_customCanUnfoldPredicate_x3f_193_ = lean_ctor_get(v___y_157_, 6);
v_univApprox_194_ = lean_ctor_get_uint8(v___y_157_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_195_ = lean_ctor_get_uint8(v___y_157_, sizeof(void*)*7 + 2);
v_cacheInferType_196_ = lean_ctor_get_uint8(v___y_157_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_186_);
v___x_197_ = l_Lean_Meta_ConfigWithKey_setTransparency(v_transparency_154_, v_keyedConfig_186_);
lean_inc(v_customCanUnfoldPredicate_x3f_193_);
lean_inc(v_synthPendingDepth_192_);
lean_inc(v_defEqCtx_x3f_191_);
lean_inc_ref(v_localInstances_190_);
lean_inc_ref(v_lctx_189_);
lean_inc(v_zetaDeltaSet_188_);
v___x_198_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_198_, 0, v___x_197_);
lean_ctor_set(v___x_198_, 1, v_zetaDeltaSet_188_);
lean_ctor_set(v___x_198_, 2, v_lctx_189_);
lean_ctor_set(v___x_198_, 3, v_localInstances_190_);
lean_ctor_set(v___x_198_, 4, v_defEqCtx_x3f_191_);
lean_ctor_set(v___x_198_, 5, v_synthPendingDepth_192_);
lean_ctor_set(v___x_198_, 6, v_customCanUnfoldPredicate_x3f_193_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*7, v_trackZetaDelta_187_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*7 + 1, v_univApprox_194_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*7 + 2, v_inTypeClassResolution_195_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*7 + 3, v_cacheInferType_196_);
v___x_199_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(v_mvarId_180_, v___x_184_, v___x_198_, v___y_158_, v___y_159_, v___y_160_);
lean_dec_ref_known(v___x_198_, 7);
v___y_163_ = v___x_199_;
goto v___jp_162_;
}
else
{
lean_object* v___x_200_; 
v___x_200_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__0___redArg(v_mvarId_180_, v___x_184_, v___y_157_, v___y_158_, v___y_159_, v___y_160_);
v___y_163_ = v___x_200_;
goto v___jp_162_;
}
v___jp_162_:
{
if (lean_ptr_tag(v___y_163_) == 0)
{
lean_object* v_a_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_171_; 
v_a_164_ = lean_ctor_get(v___y_163_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v___y_163_);
if (v_isSharedCheck_171_ == 0)
{
v___x_166_ = v___y_163_;
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_a_164_);
lean_dec(v___y_163_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_169_; 
if (v_isShared_167_ == 0)
{
v___x_169_ = v___x_166_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_a_164_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
else
{
lean_object* v_a_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_179_; 
v_a_172_ = lean_ctor_get(v___y_163_, 0);
v_isSharedCheck_179_ = !lean_is_exclusive(v___y_163_);
if (v_isSharedCheck_179_ == 0)
{
v___x_174_ = v___y_163_;
v_isShared_175_ = v_isSharedCheck_179_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_a_172_);
lean_dec(v___y_163_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_179_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_177_; 
if (v_isShared_175_ == 0)
{
v___x_177_ = v___x_174_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_a_172_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1___boxed(lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_transparency_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
uint8_t v_transparency_boxed_211_; lean_object* v_res_212_; 
v_transparency_boxed_211_ = lean_unbox(v_transparency_203_);
v_res_212_ = l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1(v_a_201_, v_a_202_, v_transparency_boxed_211_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(lean_object* v_msgData_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_){
_start:
{
lean_object* v___x_219_; lean_object* v_env_220_; uint8_t v___x_221_; lean_object* v_env_222_; lean_object* v___x_223_; lean_object* v_toCold_224_; lean_object* v_mctx_225_; lean_object* v_lctx_226_; lean_object* v_options_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_219_ = lean_st_ref_get(v___y_217_);
v_env_220_ = lean_ctor_get(v___x_219_, 0);
lean_inc_ref(v_env_220_);
lean_dec(v___x_219_);
v___x_221_ = 0;
v_env_222_ = l_Lean_Environment_setRecordingDeps(v_env_220_, v___x_221_);
v___x_223_ = lean_st_ref_get(v___y_215_);
v_toCold_224_ = lean_ctor_get(v___y_216_, 0);
v_mctx_225_ = lean_ctor_get(v___x_223_, 0);
lean_inc_ref(v_mctx_225_);
lean_dec(v___x_223_);
v_lctx_226_ = lean_ctor_get(v___y_214_, 2);
v_options_227_ = lean_ctor_get(v_toCold_224_, 2);
lean_inc_ref(v_options_227_);
lean_inc_ref(v_lctx_226_);
v___x_228_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_228_, 0, v_env_222_);
lean_ctor_set(v___x_228_, 1, v_mctx_225_);
lean_ctor_set(v___x_228_, 2, v_lctx_226_);
lean_ctor_set(v___x_228_, 3, v_options_227_);
v___x_229_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
lean_ctor_set(v___x_229_, 1, v_msgData_213_);
v___x_230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_230_, 0, v___x_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11___boxed(lean_object* v_msgData_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(v_msgData_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(lean_object* v_msg_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v_ref_244_; lean_object* v___x_245_; lean_object* v_a_246_; lean_object* v___x_248_; uint8_t v_isShared_249_; uint8_t v_isSharedCheck_254_; 
v_ref_244_ = lean_ctor_get(v___y_241_, 2);
v___x_245_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(v_msg_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_);
v_a_246_ = lean_ctor_get(v___x_245_, 0);
v_isSharedCheck_254_ = !lean_is_exclusive(v___x_245_);
if (v_isSharedCheck_254_ == 0)
{
v___x_248_ = v___x_245_;
v_isShared_249_ = v_isSharedCheck_254_;
goto v_resetjp_247_;
}
else
{
lean_inc(v_a_246_);
lean_dec(v___x_245_);
v___x_248_ = lean_box(0);
v_isShared_249_ = v_isSharedCheck_254_;
goto v_resetjp_247_;
}
v_resetjp_247_:
{
lean_object* v___x_250_; lean_object* v___x_252_; 
lean_inc(v_ref_244_);
v___x_250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_250_, 0, v_ref_244_);
lean_ctor_set(v___x_250_, 1, v_a_246_);
if (v_isShared_249_ == 0)
{
lean_ctor_set_tag(v___x_248_, 1);
lean_ctor_set(v___x_248_, 0, v___x_250_);
v___x_252_ = v___x_248_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_250_);
v___x_252_ = v_reuseFailAlloc_253_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
return v___x_252_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg___boxed(lean_object* v_msg_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(v_msg_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_);
lean_dec(v___y_259_);
lean_dec_ref(v___y_258_);
lean_dec(v___y_257_);
lean_dec_ref(v___y_256_);
return v_res_261_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9(uint8_t v___x_262_, lean_object* v_as_263_, size_t v_i_264_, size_t v_stop_265_){
_start:
{
uint8_t v___x_270_; 
v___x_270_ = lean_usize_dec_eq(v_i_264_, v_stop_265_);
if (v___x_270_ == 0)
{
lean_object* v___x_271_; 
v___x_271_ = lean_array_uget_borrowed(v_as_263_, v_i_264_);
if (!lean_is_scalar(v___x_271_))
{
goto v___jp_266_;
}
else
{
if (v___x_262_ == 0)
{
goto v___jp_266_;
}
else
{
return v___x_262_;
}
}
}
else
{
uint8_t v___x_272_; 
v___x_272_ = 0;
return v___x_272_;
}
v___jp_266_:
{
size_t v___x_267_; size_t v___x_268_; 
v___x_267_ = ((size_t)1ULL);
v___x_268_ = lean_usize_add(v_i_264_, v___x_267_);
v_i_264_ = v___x_268_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9___boxed(lean_object* v___x_273_, lean_object* v_as_274_, lean_object* v_i_275_, lean_object* v_stop_276_){
_start:
{
uint8_t v___x_19575__boxed_277_; size_t v_i_boxed_278_; size_t v_stop_boxed_279_; uint8_t v_res_280_; lean_object* v_r_281_; 
v___x_19575__boxed_277_ = lean_unbox(v___x_273_);
v_i_boxed_278_ = lean_unbox_usize(v_i_275_);
lean_dec(v_i_275_);
v_stop_boxed_279_ = lean_unbox_usize(v_stop_276_);
lean_dec(v_stop_276_);
v_res_280_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9(v___x_19575__boxed_277_, v_as_274_, v_i_boxed_278_, v_stop_boxed_279_);
lean_dec_ref(v_as_274_);
v_r_281_ = lean_box(v_res_280_);
return v_r_281_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8(uint8_t v___x_282_, lean_object* v_x_283_){
_start:
{
if (lean_ptr_tag(v_x_283_) == 0)
{
lean_object* v_cs_284_; lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v_cs_284_ = lean_ctor_get(v_x_283_, 0);
v___x_285_ = lean_unsigned_to_nat(0u);
v___x_286_ = lean_array_get_size(v_cs_284_);
v___x_287_ = lean_nat_dec_lt(v___x_285_, v___x_286_);
if (v___x_287_ == 0)
{
return v___x_287_;
}
else
{
size_t v___x_288_; size_t v___x_289_; uint8_t v___x_290_; 
v___x_288_ = ((size_t)0ULL);
v___x_289_ = lean_usize_of_nat(v___x_286_);
v___x_290_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14(v___x_282_, v_cs_284_, v___x_288_, v___x_289_);
return v___x_290_;
}
}
else
{
lean_object* v_vs_291_; lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v_vs_291_ = lean_ctor_get(v_x_283_, 0);
v___x_292_ = lean_unsigned_to_nat(0u);
v___x_293_ = lean_array_get_size(v_vs_291_);
v___x_294_ = lean_nat_dec_lt(v___x_292_, v___x_293_);
if (v___x_294_ == 0)
{
return v___x_294_;
}
else
{
size_t v___x_295_; size_t v___x_296_; uint8_t v___x_297_; 
v___x_295_ = ((size_t)0ULL);
v___x_296_ = lean_usize_of_nat(v___x_293_);
v___x_297_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9(v___x_282_, v_vs_291_, v___x_295_, v___x_296_);
return v___x_297_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14(uint8_t v___x_298_, lean_object* v_as_299_, size_t v_i_300_, size_t v_stop_301_){
_start:
{
uint8_t v___x_302_; 
v___x_302_ = lean_usize_dec_eq(v_i_300_, v_stop_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_303_ = lean_array_uget_borrowed(v_as_299_, v_i_300_);
v___x_304_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8(v___x_298_, v___x_303_);
if (v___x_304_ == 0)
{
size_t v___x_305_; size_t v___x_306_; 
v___x_305_ = ((size_t)1ULL);
v___x_306_ = lean_usize_add(v_i_300_, v___x_305_);
v_i_300_ = v___x_306_;
goto _start;
}
else
{
return v___x_304_;
}
}
else
{
uint8_t v___x_308_; 
v___x_308_ = 0;
return v___x_308_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14___boxed(lean_object* v___x_309_, lean_object* v_as_310_, lean_object* v_i_311_, lean_object* v_stop_312_){
_start:
{
uint8_t v___x_19593__boxed_313_; size_t v_i_boxed_314_; size_t v_stop_boxed_315_; uint8_t v_res_316_; lean_object* v_r_317_; 
v___x_19593__boxed_313_ = lean_unbox(v___x_309_);
v_i_boxed_314_ = lean_unbox_usize(v_i_311_);
lean_dec(v_i_311_);
v_stop_boxed_315_ = lean_unbox_usize(v_stop_312_);
lean_dec(v_stop_312_);
v_res_316_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8_spec__14(v___x_19593__boxed_313_, v_as_310_, v_i_boxed_314_, v_stop_boxed_315_);
lean_dec_ref(v_as_310_);
v_r_317_ = lean_box(v_res_316_);
return v_r_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8___boxed(lean_object* v___x_318_, lean_object* v_x_319_){
_start:
{
uint8_t v___x_19601__boxed_320_; uint8_t v_res_321_; lean_object* v_r_322_; 
v___x_19601__boxed_320_ = lean_unbox(v___x_318_);
v_res_321_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8(v___x_19601__boxed_320_, v_x_319_);
lean_dec_ref(v_x_319_);
v_r_322_ = lean_box(v_res_321_);
return v_r_322_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5(uint8_t v___x_323_, lean_object* v_t_324_){
_start:
{
lean_object* v_root_325_; lean_object* v_tail_326_; uint8_t v___x_327_; 
v_root_325_ = lean_ctor_get(v_t_324_, 0);
v_tail_326_ = lean_ctor_get(v_t_324_, 1);
v___x_327_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__8(v___x_323_, v_root_325_);
if (v___x_327_ == 0)
{
lean_object* v___x_328_; lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_328_ = lean_unsigned_to_nat(0u);
v___x_329_ = lean_array_get_size(v_tail_326_);
v___x_330_ = lean_nat_dec_lt(v___x_328_, v___x_329_);
if (v___x_330_ == 0)
{
return v___x_330_;
}
else
{
size_t v___x_331_; size_t v___x_332_; uint8_t v___x_333_; 
v___x_331_ = ((size_t)0ULL);
v___x_332_ = lean_usize_of_nat(v___x_329_);
v___x_333_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5_spec__9(v___x_323_, v_tail_326_, v___x_331_, v___x_332_);
return v___x_333_;
}
}
else
{
return v___x_327_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5___boxed(lean_object* v___x_334_, lean_object* v_t_335_){
_start:
{
uint8_t v___x_19644__boxed_336_; uint8_t v_res_337_; lean_object* v_r_338_; 
v___x_19644__boxed_336_ = lean_unbox(v___x_334_);
v_res_337_ = l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5(v___x_19644__boxed_336_, v_t_335_);
lean_dec_ref(v_t_335_);
v_r_338_ = lean_box(v_res_337_);
return v_r_338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17(uint8_t v___x_341_, lean_object* v_as_342_, size_t v_sz_343_, size_t v_i_344_, lean_object* v_b_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_){
_start:
{
uint8_t v___x_353_; 
v___x_353_ = lean_usize_dec_lt(v_i_344_, v_sz_343_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; 
v___x_354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_354_, 0, v_b_345_);
return v___x_354_;
}
else
{
lean_object* v_snd_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_399_; 
v_snd_355_ = lean_ctor_get(v_b_345_, 1);
v_isSharedCheck_399_ = !lean_is_exclusive(v_b_345_);
if (v_isSharedCheck_399_ == 0)
{
lean_object* v_unused_400_; 
v_unused_400_ = lean_ctor_get(v_b_345_, 0);
lean_dec(v_unused_400_);
v___x_357_ = v_b_345_;
v_isShared_358_ = v_isSharedCheck_399_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_snd_355_);
lean_dec(v_b_345_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_399_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_359_; lean_object* v_a_361_; lean_object* v_a_368_; 
v___x_359_ = lean_box(0);
v_a_368_ = lean_array_uget_borrowed(v_as_342_, v_i_344_);
if (!lean_is_scalar(v_a_368_))
{
lean_object* v_val_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
lean_dec(v_snd_355_);
v_val_369_ = lean_ctor_get(v_a_368_, 0);
v___x_370_ = lean_box(0);
v___x_371_ = l_Lean_LocalDecl_type(v_val_369_);
v___x_372_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0));
v___x_373_ = l_Lean_LocalDecl_userName(v_val_369_);
v___x_374_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_373_, v___x_341_);
v___x_375_ = lean_string_append(v___x_372_, v___x_374_);
lean_dec_ref(v___x_374_);
lean_inc_ref(v___x_375_);
v___x_376_ = l_Lean_Expr_checkMaxShared(v___x_371_, v___x_375_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
if (lean_ptr_tag(v___x_376_) == 0)
{
uint8_t v___x_377_; lean_object* v___x_378_; 
lean_dec_ref_known(v___x_376_, 1);
v___x_377_ = 0;
v___x_378_ = l_Lean_LocalDecl_value_x3f(v_val_369_, v___x_377_);
if (lean_obj_tag(v___x_378_) == 1)
{
lean_object* v_val_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v_val_379_ = lean_ctor_get(v___x_378_, 0);
lean_inc(v_val_379_);
lean_dec_ref_known(v___x_378_, 1);
v___x_380_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1));
v___x_381_ = lean_string_append(v___x_375_, v___x_380_);
v___x_382_ = l_Lean_Expr_checkMaxShared(v_val_379_, v___x_381_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_);
if (lean_ptr_tag(v___x_382_) == 0)
{
lean_dec_ref_known(v___x_382_, 1);
v_a_361_ = v___x_370_;
goto v___jp_360_;
}
else
{
lean_object* v_a_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_390_; 
lean_del_object(v___x_357_);
v_a_383_ = lean_ctor_get(v___x_382_, 0);
v_isSharedCheck_390_ = !lean_is_exclusive(v___x_382_);
if (v_isSharedCheck_390_ == 0)
{
v___x_385_ = v___x_382_;
v_isShared_386_ = v_isSharedCheck_390_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_a_383_);
lean_dec(v___x_382_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_390_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_388_; 
if (v_isShared_386_ == 0)
{
v___x_388_ = v___x_385_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_a_383_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
}
else
{
lean_dec(v___x_378_);
lean_dec_ref(v___x_375_);
v_a_361_ = v___x_370_;
goto v___jp_360_;
}
}
else
{
lean_object* v_a_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_398_; 
lean_dec_ref(v___x_375_);
lean_del_object(v___x_357_);
v_a_391_ = lean_ctor_get(v___x_376_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v___x_376_);
if (v_isSharedCheck_398_ == 0)
{
v___x_393_ = v___x_376_;
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_a_391_);
lean_dec(v___x_376_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_396_; 
if (v_isShared_394_ == 0)
{
v___x_396_ = v___x_393_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_a_391_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
return v___x_396_;
}
}
}
}
else
{
v_a_361_ = v_snd_355_;
goto v___jp_360_;
}
v___jp_360_:
{
lean_object* v___x_363_; 
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 1, v_a_361_);
lean_ctor_set(v___x_357_, 0, v___x_359_);
v___x_363_ = v___x_357_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_359_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_a_361_);
v___x_363_ = v_reuseFailAlloc_367_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
size_t v___x_364_; size_t v___x_365_; 
v___x_364_ = ((size_t)1ULL);
v___x_365_ = lean_usize_add(v_i_344_, v___x_364_);
v_i_344_ = v___x_365_;
v_b_345_ = v___x_363_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___boxed(lean_object* v___x_401_, lean_object* v_as_402_, lean_object* v_sz_403_, lean_object* v_i_404_, lean_object* v_b_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
uint8_t v___x_19665__boxed_413_; size_t v_sz_boxed_414_; size_t v_i_boxed_415_; lean_object* v_res_416_; 
v___x_19665__boxed_413_ = lean_unbox(v___x_401_);
v_sz_boxed_414_ = lean_unbox_usize(v_sz_403_);
lean_dec(v_sz_403_);
v_i_boxed_415_ = lean_unbox_usize(v_i_404_);
lean_dec(v_i_404_);
v_res_416_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17(v___x_19665__boxed_413_, v_as_402_, v_sz_boxed_414_, v_i_boxed_415_, v_b_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
lean_dec(v___y_411_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec(v___y_407_);
lean_dec_ref(v___y_406_);
lean_dec_ref(v_as_402_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9(uint8_t v___x_417_, lean_object* v_as_418_, size_t v_sz_419_, size_t v_i_420_, lean_object* v_b_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
uint8_t v___x_429_; 
v___x_429_ = lean_usize_dec_lt(v_i_420_, v_sz_419_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; 
v___x_430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_430_, 0, v_b_421_);
return v___x_430_;
}
else
{
lean_object* v_snd_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_475_; 
v_snd_431_ = lean_ctor_get(v_b_421_, 1);
v_isSharedCheck_475_ = !lean_is_exclusive(v_b_421_);
if (v_isSharedCheck_475_ == 0)
{
lean_object* v_unused_476_; 
v_unused_476_ = lean_ctor_get(v_b_421_, 0);
lean_dec(v_unused_476_);
v___x_433_ = v_b_421_;
v_isShared_434_ = v_isSharedCheck_475_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_snd_431_);
lean_dec(v_b_421_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_475_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v_a_437_; lean_object* v_a_444_; 
v___x_435_ = lean_box(0);
v_a_444_ = lean_array_uget_borrowed(v_as_418_, v_i_420_);
if (!lean_is_scalar(v_a_444_))
{
lean_object* v_val_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
lean_dec(v_snd_431_);
v_val_445_ = lean_ctor_get(v_a_444_, 0);
v___x_446_ = lean_box(0);
v___x_447_ = l_Lean_LocalDecl_type(v_val_445_);
v___x_448_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0));
v___x_449_ = l_Lean_LocalDecl_userName(v_val_445_);
v___x_450_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_449_, v___x_417_);
v___x_451_ = lean_string_append(v___x_448_, v___x_450_);
lean_dec_ref(v___x_450_);
lean_inc_ref(v___x_451_);
v___x_452_ = l_Lean_Expr_checkMaxShared(v___x_447_, v___x_451_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
if (lean_ptr_tag(v___x_452_) == 0)
{
uint8_t v___x_453_; lean_object* v___x_454_; 
lean_dec_ref_known(v___x_452_, 1);
v___x_453_ = 0;
v___x_454_ = l_Lean_LocalDecl_value_x3f(v_val_445_, v___x_453_);
if (lean_obj_tag(v___x_454_) == 1)
{
lean_object* v_val_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v_val_455_ = lean_ctor_get(v___x_454_, 0);
lean_inc(v_val_455_);
lean_dec_ref_known(v___x_454_, 1);
v___x_456_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1));
v___x_457_ = lean_string_append(v___x_451_, v___x_456_);
v___x_458_ = l_Lean_Expr_checkMaxShared(v_val_455_, v___x_457_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
if (lean_ptr_tag(v___x_458_) == 0)
{
lean_dec_ref_known(v___x_458_, 1);
v_a_437_ = v___x_446_;
goto v___jp_436_;
}
else
{
lean_object* v_a_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_466_; 
lean_del_object(v___x_433_);
v_a_459_ = lean_ctor_get(v___x_458_, 0);
v_isSharedCheck_466_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_466_ == 0)
{
v___x_461_ = v___x_458_;
v_isShared_462_ = v_isSharedCheck_466_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_a_459_);
lean_dec(v___x_458_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_466_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_464_; 
if (v_isShared_462_ == 0)
{
v___x_464_ = v___x_461_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v_a_459_);
v___x_464_ = v_reuseFailAlloc_465_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
return v___x_464_;
}
}
}
}
else
{
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v_a_437_ = v___x_446_;
goto v___jp_436_;
}
}
else
{
lean_object* v_a_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_474_; 
lean_dec_ref(v___x_451_);
lean_del_object(v___x_433_);
v_a_467_ = lean_ctor_get(v___x_452_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v___x_452_);
if (v_isSharedCheck_474_ == 0)
{
v___x_469_ = v___x_452_;
v_isShared_470_ = v_isSharedCheck_474_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_a_467_);
lean_dec(v___x_452_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_474_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v___x_472_; 
if (v_isShared_470_ == 0)
{
v___x_472_ = v___x_469_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v_a_467_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
return v___x_472_;
}
}
}
}
else
{
v_a_437_ = v_snd_431_;
goto v___jp_436_;
}
v___jp_436_:
{
lean_object* v___x_439_; 
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 1, v_a_437_);
lean_ctor_set(v___x_433_, 0, v___x_435_);
v___x_439_ = v___x_433_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v___x_435_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_a_437_);
v___x_439_ = v_reuseFailAlloc_443_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
size_t v___x_440_; size_t v___x_441_; lean_object* v___x_442_; 
v___x_440_ = ((size_t)1ULL);
v___x_441_ = lean_usize_add(v_i_420_, v___x_440_);
v___x_442_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17(v___x_417_, v_as_418_, v_sz_419_, v___x_441_, v___x_439_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
return v___x_442_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9___boxed(lean_object* v___x_477_, lean_object* v_as_478_, lean_object* v_sz_479_, lean_object* v_i_480_, lean_object* v_b_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_){
_start:
{
uint8_t v___x_19787__boxed_489_; size_t v_sz_boxed_490_; size_t v_i_boxed_491_; lean_object* v_res_492_; 
v___x_19787__boxed_489_ = lean_unbox(v___x_477_);
v_sz_boxed_490_ = lean_unbox_usize(v_sz_479_);
lean_dec(v_sz_479_);
v_i_boxed_491_ = lean_unbox_usize(v_i_480_);
lean_dec(v_i_480_);
v_res_492_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9(v___x_19787__boxed_489_, v_as_478_, v_sz_boxed_490_, v_i_boxed_491_, v_b_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
lean_dec(v___y_487_);
lean_dec_ref(v___y_486_);
lean_dec(v___y_485_);
lean_dec_ref(v___y_484_);
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec_ref(v_as_478_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(lean_object* v_init_493_, uint8_t v___x_494_, lean_object* v_n_495_, lean_object* v_b_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
if (lean_ptr_tag(v_n_495_) == 0)
{
lean_object* v_cs_504_; lean_object* v___x_505_; lean_object* v___x_506_; size_t v_sz_507_; size_t v___x_508_; lean_object* v___x_509_; 
v_cs_504_ = lean_ctor_get(v_n_495_, 0);
v___x_505_ = lean_box(0);
v___x_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
lean_ctor_set(v___x_506_, 1, v_b_496_);
v_sz_507_ = lean_array_size(v_cs_504_);
v___x_508_ = ((size_t)0ULL);
v___x_509_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8(v_init_493_, v___x_494_, v_cs_504_, v_sz_507_, v___x_508_, v___x_506_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
if (lean_ptr_tag(v___x_509_) == 0)
{
lean_object* v_a_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_524_; 
v_a_510_ = lean_ctor_get(v___x_509_, 0);
v_isSharedCheck_524_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_524_ == 0)
{
v___x_512_ = v___x_509_;
v_isShared_513_ = v_isSharedCheck_524_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_a_510_);
lean_dec(v___x_509_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_524_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v_fst_514_; 
v_fst_514_ = lean_ctor_get(v_a_510_, 0);
if (!lean_is_scalar(v_fst_514_))
{
lean_object* v_val_520_; lean_object* v___x_522_; 
lean_inc_ref(v_fst_514_);
lean_dec(v_a_510_);
v_val_520_ = lean_ctor_get(v_fst_514_, 0);
lean_inc(v_val_520_);
lean_dec_ref_known(v_fst_514_, 1);
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 0, v_val_520_);
v___x_522_ = v___x_512_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v_val_520_);
v___x_522_ = v_reuseFailAlloc_523_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
return v___x_522_;
}
}
else
{
lean_object* v_snd_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
v_snd_515_ = lean_ctor_get(v_a_510_, 1);
lean_inc(v_snd_515_);
lean_dec(v_a_510_);
v___x_516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_516_, 0, v_snd_515_);
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 0, v___x_516_);
v___x_518_ = v___x_512_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_516_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
}
}
else
{
lean_object* v_a_525_; lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_532_; 
v_a_525_ = lean_ctor_get(v___x_509_, 0);
v_isSharedCheck_532_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_532_ == 0)
{
v___x_527_ = v___x_509_;
v_isShared_528_ = v_isSharedCheck_532_;
goto v_resetjp_526_;
}
else
{
lean_inc(v_a_525_);
lean_dec(v___x_509_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_532_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
lean_object* v___x_530_; 
if (v_isShared_528_ == 0)
{
v___x_530_ = v___x_527_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v_a_525_);
v___x_530_ = v_reuseFailAlloc_531_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
return v___x_530_;
}
}
}
}
else
{
lean_object* v_vs_533_; lean_object* v___x_534_; lean_object* v___x_535_; size_t v_sz_536_; size_t v___x_537_; lean_object* v___x_538_; 
v_vs_533_ = lean_ctor_get(v_n_495_, 0);
v___x_534_ = lean_box(0);
v___x_535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_535_, 0, v___x_534_);
lean_ctor_set(v___x_535_, 1, v_b_496_);
v_sz_536_ = lean_array_size(v_vs_533_);
v___x_537_ = ((size_t)0ULL);
v___x_538_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9(v___x_494_, v_vs_533_, v_sz_536_, v___x_537_, v___x_535_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
if (lean_ptr_tag(v___x_538_) == 0)
{
lean_object* v_a_539_; lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_553_; 
v_a_539_ = lean_ctor_get(v___x_538_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v___x_538_);
if (v_isSharedCheck_553_ == 0)
{
v___x_541_ = v___x_538_;
v_isShared_542_ = v_isSharedCheck_553_;
goto v_resetjp_540_;
}
else
{
lean_inc(v_a_539_);
lean_dec(v___x_538_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_553_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v_fst_543_; 
v_fst_543_ = lean_ctor_get(v_a_539_, 0);
if (!lean_is_scalar(v_fst_543_))
{
lean_object* v_val_549_; lean_object* v___x_551_; 
lean_inc_ref(v_fst_543_);
lean_dec(v_a_539_);
v_val_549_ = lean_ctor_get(v_fst_543_, 0);
lean_inc(v_val_549_);
lean_dec_ref_known(v_fst_543_, 1);
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 0, v_val_549_);
v___x_551_ = v___x_541_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v_val_549_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
else
{
lean_object* v_snd_544_; lean_object* v___x_545_; lean_object* v___x_547_; 
v_snd_544_ = lean_ctor_get(v_a_539_, 1);
lean_inc(v_snd_544_);
lean_dec(v_a_539_);
v___x_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_545_, 0, v_snd_544_);
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 0, v___x_545_);
v___x_547_ = v___x_541_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_545_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
}
else
{
lean_object* v_a_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_561_; 
v_a_554_ = lean_ctor_get(v___x_538_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_538_);
if (v_isSharedCheck_561_ == 0)
{
v___x_556_ = v___x_538_;
v_isShared_557_ = v_isSharedCheck_561_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_a_554_);
lean_dec(v___x_538_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8(lean_object* v_init_562_, uint8_t v___x_563_, lean_object* v_as_564_, size_t v_sz_565_, size_t v_i_566_, lean_object* v_b_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_){
_start:
{
uint8_t v___x_575_; 
v___x_575_ = lean_usize_dec_lt(v_i_566_, v_sz_565_);
if (v___x_575_ == 0)
{
lean_object* v___x_576_; 
v___x_576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_576_, 0, v_b_567_);
return v___x_576_;
}
else
{
lean_object* v_snd_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_611_; 
v_snd_577_ = lean_ctor_get(v_b_567_, 1);
v_isSharedCheck_611_ = !lean_is_exclusive(v_b_567_);
if (v_isSharedCheck_611_ == 0)
{
lean_object* v_unused_612_; 
v_unused_612_ = lean_ctor_get(v_b_567_, 0);
lean_dec(v_unused_612_);
v___x_579_ = v_b_567_;
v_isShared_580_ = v_isSharedCheck_611_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_snd_577_);
lean_dec(v_b_567_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_611_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_581_; lean_object* v_a_582_; lean_object* v___x_583_; 
v___x_581_ = lean_box(0);
v_a_582_ = lean_array_uget_borrowed(v_as_564_, v_i_566_);
lean_inc(v_snd_577_);
v___x_583_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(v_init_562_, v___x_563_, v_a_582_, v_snd_577_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_);
if (lean_ptr_tag(v___x_583_) == 0)
{
lean_object* v_a_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_602_; 
v_a_584_ = lean_ctor_get(v___x_583_, 0);
v_isSharedCheck_602_ = !lean_is_exclusive(v___x_583_);
if (v_isSharedCheck_602_ == 0)
{
v___x_586_ = v___x_583_;
v_isShared_587_ = v_isSharedCheck_602_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_a_584_);
lean_dec(v___x_583_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_602_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
if (lean_obj_tag(v_a_584_) == 0)
{
lean_object* v___x_588_; lean_object* v___x_590_; 
v___x_588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_588_, 0, v_a_584_);
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 0, v___x_588_);
v___x_590_ = v___x_579_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v___x_588_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v_snd_577_);
v___x_590_ = v_reuseFailAlloc_594_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
lean_object* v___x_592_; 
if (v_isShared_587_ == 0)
{
lean_ctor_set(v___x_586_, 0, v___x_590_);
v___x_592_ = v___x_586_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v___x_590_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
else
{
lean_object* v_a_595_; lean_object* v___x_597_; 
lean_del_object(v___x_586_);
lean_dec(v_snd_577_);
v_a_595_ = lean_ctor_get(v_a_584_, 0);
lean_inc(v_a_595_);
lean_dec_ref_known(v_a_584_, 1);
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 1, v_a_595_);
lean_ctor_set(v___x_579_, 0, v___x_581_);
v___x_597_ = v___x_579_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v___x_581_);
lean_ctor_set(v_reuseFailAlloc_601_, 1, v_a_595_);
v___x_597_ = v_reuseFailAlloc_601_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
size_t v___x_598_; size_t v___x_599_; 
v___x_598_ = ((size_t)1ULL);
v___x_599_ = lean_usize_add(v_i_566_, v___x_598_);
v_i_566_ = v___x_599_;
v_b_567_ = v___x_597_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_610_; 
lean_del_object(v___x_579_);
lean_dec(v_snd_577_);
v_a_603_ = lean_ctor_get(v___x_583_, 0);
v_isSharedCheck_610_ = !lean_is_exclusive(v___x_583_);
if (v_isSharedCheck_610_ == 0)
{
v___x_605_ = v___x_583_;
v_isShared_606_ = v_isSharedCheck_610_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_a_603_);
lean_dec(v___x_583_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_610_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
lean_object* v___x_608_; 
if (v_isShared_606_ == 0)
{
v___x_608_ = v___x_605_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_a_603_);
v___x_608_ = v_reuseFailAlloc_609_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
return v___x_608_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8___boxed(lean_object* v_init_613_, lean_object* v___x_614_, lean_object* v_as_615_, lean_object* v_sz_616_, lean_object* v_i_617_, lean_object* v_b_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
uint8_t v___x_19905__boxed_626_; size_t v_sz_boxed_627_; size_t v_i_boxed_628_; lean_object* v_res_629_; 
v___x_19905__boxed_626_ = lean_unbox(v___x_614_);
v_sz_boxed_627_ = lean_unbox_usize(v_sz_616_);
lean_dec(v_sz_616_);
v_i_boxed_628_ = lean_unbox_usize(v_i_617_);
lean_dec(v_i_617_);
v_res_629_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__8(v_init_613_, v___x_19905__boxed_626_, v_as_615_, v_sz_boxed_627_, v_i_boxed_628_, v_b_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_);
lean_dec(v___y_624_);
lean_dec_ref(v___y_623_);
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
lean_dec(v___y_620_);
lean_dec_ref(v___y_619_);
lean_dec_ref(v_as_615_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5___boxed(lean_object* v_init_630_, lean_object* v___x_631_, lean_object* v_n_632_, lean_object* v_b_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_){
_start:
{
uint8_t v___x_19929__boxed_641_; lean_object* v_res_642_; 
v___x_19929__boxed_641_ = lean_unbox(v___x_631_);
v_res_642_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(v_init_630_, v___x_19929__boxed_641_, v_n_632_, v_b_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_);
lean_dec(v___y_639_);
lean_dec_ref(v___y_638_);
lean_dec(v___y_637_);
lean_dec_ref(v___y_636_);
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec_ref(v_n_632_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11(uint8_t v___x_643_, lean_object* v_as_644_, size_t v_sz_645_, size_t v_i_646_, lean_object* v_b_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
uint8_t v___x_655_; 
v___x_655_ = lean_usize_dec_lt(v_i_646_, v_sz_645_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; 
v___x_656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_656_, 0, v_b_647_);
return v___x_656_;
}
else
{
lean_object* v_snd_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_701_; 
v_snd_657_ = lean_ctor_get(v_b_647_, 1);
v_isSharedCheck_701_ = !lean_is_exclusive(v_b_647_);
if (v_isSharedCheck_701_ == 0)
{
lean_object* v_unused_702_; 
v_unused_702_ = lean_ctor_get(v_b_647_, 0);
lean_dec(v_unused_702_);
v___x_659_ = v_b_647_;
v_isShared_660_ = v_isSharedCheck_701_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_snd_657_);
lean_dec(v_b_647_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_701_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_661_; lean_object* v_a_663_; lean_object* v_a_670_; 
v___x_661_ = lean_box(0);
v_a_670_ = lean_array_uget_borrowed(v_as_644_, v_i_646_);
if (!lean_is_scalar(v_a_670_))
{
lean_object* v_val_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
lean_dec(v_snd_657_);
v_val_671_ = lean_ctor_get(v_a_670_, 0);
v___x_672_ = lean_box(0);
v___x_673_ = l_Lean_LocalDecl_type(v_val_671_);
v___x_674_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0));
v___x_675_ = l_Lean_LocalDecl_userName(v_val_671_);
v___x_676_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_675_, v___x_643_);
v___x_677_ = lean_string_append(v___x_674_, v___x_676_);
lean_dec_ref(v___x_676_);
lean_inc_ref(v___x_677_);
v___x_678_ = l_Lean_Expr_checkMaxShared(v___x_673_, v___x_677_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_);
if (lean_ptr_tag(v___x_678_) == 0)
{
uint8_t v___x_679_; lean_object* v___x_680_; 
lean_dec_ref_known(v___x_678_, 1);
v___x_679_ = 0;
v___x_680_ = l_Lean_LocalDecl_value_x3f(v_val_671_, v___x_679_);
if (lean_obj_tag(v___x_680_) == 1)
{
lean_object* v_val_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v_val_681_ = lean_ctor_get(v___x_680_, 0);
lean_inc(v_val_681_);
lean_dec_ref_known(v___x_680_, 1);
v___x_682_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1));
v___x_683_ = lean_string_append(v___x_677_, v___x_682_);
v___x_684_ = l_Lean_Expr_checkMaxShared(v_val_681_, v___x_683_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_);
if (lean_ptr_tag(v___x_684_) == 0)
{
lean_dec_ref_known(v___x_684_, 1);
v_a_663_ = v___x_672_;
goto v___jp_662_;
}
else
{
lean_object* v_a_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_692_; 
lean_del_object(v___x_659_);
v_a_685_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_692_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_692_ == 0)
{
v___x_687_ = v___x_684_;
v_isShared_688_ = v_isSharedCheck_692_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_a_685_);
lean_dec(v___x_684_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_692_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_690_; 
if (v_isShared_688_ == 0)
{
v___x_690_ = v___x_687_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_a_685_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
else
{
lean_dec(v___x_680_);
lean_dec_ref(v___x_677_);
v_a_663_ = v___x_672_;
goto v___jp_662_;
}
}
else
{
lean_object* v_a_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_700_; 
lean_dec_ref(v___x_677_);
lean_del_object(v___x_659_);
v_a_693_ = lean_ctor_get(v___x_678_, 0);
v_isSharedCheck_700_ = !lean_is_exclusive(v___x_678_);
if (v_isSharedCheck_700_ == 0)
{
v___x_695_ = v___x_678_;
v_isShared_696_ = v_isSharedCheck_700_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_a_693_);
lean_dec(v___x_678_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_700_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
lean_object* v___x_698_; 
if (v_isShared_696_ == 0)
{
v___x_698_ = v___x_695_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v_a_693_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
}
}
else
{
v_a_663_ = v_snd_657_;
goto v___jp_662_;
}
v___jp_662_:
{
lean_object* v___x_665_; 
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v_a_663_);
lean_ctor_set(v___x_659_, 0, v___x_661_);
v___x_665_ = v___x_659_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v___x_661_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_a_663_);
v___x_665_ = v_reuseFailAlloc_669_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
size_t v___x_666_; size_t v___x_667_; 
v___x_666_ = ((size_t)1ULL);
v___x_667_ = lean_usize_add(v_i_646_, v___x_666_);
v_i_646_ = v___x_667_;
v_b_647_ = v___x_665_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11___boxed(lean_object* v___x_703_, lean_object* v_as_704_, lean_object* v_sz_705_, lean_object* v_i_706_, lean_object* v_b_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_){
_start:
{
uint8_t v___x_20132__boxed_715_; size_t v_sz_boxed_716_; size_t v_i_boxed_717_; lean_object* v_res_718_; 
v___x_20132__boxed_715_ = lean_unbox(v___x_703_);
v_sz_boxed_716_ = lean_unbox_usize(v_sz_705_);
lean_dec(v_sz_705_);
v_i_boxed_717_ = lean_unbox_usize(v_i_706_);
lean_dec(v_i_706_);
v_res_718_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11(v___x_20132__boxed_715_, v_as_704_, v_sz_boxed_716_, v_i_boxed_717_, v_b_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_, v___y_713_);
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec(v___y_711_);
lean_dec_ref(v___y_710_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec_ref(v_as_704_);
return v_res_718_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6(uint8_t v___x_719_, lean_object* v_as_720_, size_t v_sz_721_, size_t v_i_722_, lean_object* v_b_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
uint8_t v___x_731_; 
v___x_731_ = lean_usize_dec_lt(v_i_722_, v_sz_721_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; 
v___x_732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_732_, 0, v_b_723_);
return v___x_732_;
}
else
{
lean_object* v_snd_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_777_; 
v_snd_733_ = lean_ctor_get(v_b_723_, 1);
v_isSharedCheck_777_ = !lean_is_exclusive(v_b_723_);
if (v_isSharedCheck_777_ == 0)
{
lean_object* v_unused_778_; 
v_unused_778_ = lean_ctor_get(v_b_723_, 0);
lean_dec(v_unused_778_);
v___x_735_ = v_b_723_;
v_isShared_736_ = v_isSharedCheck_777_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_snd_733_);
lean_dec(v_b_723_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_777_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
lean_object* v___x_737_; lean_object* v_a_739_; lean_object* v_a_746_; 
v___x_737_ = lean_box(0);
v_a_746_ = lean_array_uget_borrowed(v_as_720_, v_i_722_);
if (!lean_is_scalar(v_a_746_))
{
lean_object* v_val_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
lean_dec(v_snd_733_);
v_val_747_ = lean_ctor_get(v_a_746_, 0);
v___x_748_ = lean_box(0);
v___x_749_ = l_Lean_LocalDecl_type(v_val_747_);
v___x_750_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__0));
v___x_751_ = l_Lean_LocalDecl_userName(v_val_747_);
v___x_752_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_751_, v___x_719_);
v___x_753_ = lean_string_append(v___x_750_, v___x_752_);
lean_dec_ref(v___x_752_);
lean_inc_ref(v___x_753_);
v___x_754_ = l_Lean_Expr_checkMaxShared(v___x_749_, v___x_753_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
if (lean_ptr_tag(v___x_754_) == 0)
{
uint8_t v___x_755_; lean_object* v___x_756_; 
lean_dec_ref_known(v___x_754_, 1);
v___x_755_ = 0;
v___x_756_ = l_Lean_LocalDecl_value_x3f(v_val_747_, v___x_755_);
if (lean_obj_tag(v___x_756_) == 1)
{
lean_object* v_val_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; 
v_val_757_ = lean_ctor_get(v___x_756_, 0);
lean_inc(v_val_757_);
lean_dec_ref_known(v___x_756_, 1);
v___x_758_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5_spec__9_spec__17___closed__1));
v___x_759_ = lean_string_append(v___x_753_, v___x_758_);
v___x_760_ = l_Lean_Expr_checkMaxShared(v_val_757_, v___x_759_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
if (lean_ptr_tag(v___x_760_) == 0)
{
lean_dec_ref_known(v___x_760_, 1);
v_a_739_ = v___x_748_;
goto v___jp_738_;
}
else
{
lean_object* v_a_761_; lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_768_; 
lean_del_object(v___x_735_);
v_a_761_ = lean_ctor_get(v___x_760_, 0);
v_isSharedCheck_768_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_768_ == 0)
{
v___x_763_ = v___x_760_;
v_isShared_764_ = v_isSharedCheck_768_;
goto v_resetjp_762_;
}
else
{
lean_inc(v_a_761_);
lean_dec(v___x_760_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_768_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v___x_766_; 
if (v_isShared_764_ == 0)
{
v___x_766_ = v___x_763_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_a_761_);
v___x_766_ = v_reuseFailAlloc_767_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
return v___x_766_;
}
}
}
}
else
{
lean_dec(v___x_756_);
lean_dec_ref(v___x_753_);
v_a_739_ = v___x_748_;
goto v___jp_738_;
}
}
else
{
lean_object* v_a_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_776_; 
lean_dec_ref(v___x_753_);
lean_del_object(v___x_735_);
v_a_769_ = lean_ctor_get(v___x_754_, 0);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_754_);
if (v_isSharedCheck_776_ == 0)
{
v___x_771_ = v___x_754_;
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_a_769_);
lean_dec(v___x_754_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_774_; 
if (v_isShared_772_ == 0)
{
v___x_774_ = v___x_771_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_a_769_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
}
}
else
{
v_a_739_ = v_snd_733_;
goto v___jp_738_;
}
v___jp_738_:
{
lean_object* v___x_741_; 
if (v_isShared_736_ == 0)
{
lean_ctor_set(v___x_735_, 1, v_a_739_);
lean_ctor_set(v___x_735_, 0, v___x_737_);
v___x_741_ = v___x_735_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v___x_737_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v_a_739_);
v___x_741_ = v_reuseFailAlloc_745_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
size_t v___x_742_; size_t v___x_743_; lean_object* v___x_744_; 
v___x_742_ = ((size_t)1ULL);
v___x_743_ = lean_usize_add(v_i_722_, v___x_742_);
v___x_744_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6_spec__11(v___x_719_, v_as_720_, v_sz_721_, v___x_743_, v___x_741_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_);
return v___x_744_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6___boxed(lean_object* v___x_779_, lean_object* v_as_780_, lean_object* v_sz_781_, lean_object* v_i_782_, lean_object* v_b_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_){
_start:
{
uint8_t v___x_20252__boxed_791_; size_t v_sz_boxed_792_; size_t v_i_boxed_793_; lean_object* v_res_794_; 
v___x_20252__boxed_791_ = lean_unbox(v___x_779_);
v_sz_boxed_792_ = lean_unbox_usize(v_sz_781_);
lean_dec(v_sz_781_);
v_i_boxed_793_ = lean_unbox_usize(v_i_782_);
lean_dec(v_i_782_);
v_res_794_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6(v___x_20252__boxed_791_, v_as_780_, v_sz_boxed_792_, v_i_boxed_793_, v_b_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec_ref(v_as_780_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4(uint8_t v___x_795_, lean_object* v_t_796_, lean_object* v_init_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_){
_start:
{
lean_object* v_root_805_; lean_object* v_tail_806_; lean_object* v___x_807_; 
v_root_805_ = lean_ctor_get(v_t_796_, 0);
v_tail_806_ = lean_ctor_get(v_t_796_, 1);
v___x_807_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__5(v_init_797_, v___x_795_, v_root_805_, v_init_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
if (lean_ptr_tag(v___x_807_) == 0)
{
lean_object* v_a_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_844_; 
v_a_808_ = lean_ctor_get(v___x_807_, 0);
v_isSharedCheck_844_ = !lean_is_exclusive(v___x_807_);
if (v_isSharedCheck_844_ == 0)
{
v___x_810_ = v___x_807_;
v_isShared_811_ = v_isSharedCheck_844_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_a_808_);
lean_dec(v___x_807_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_844_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
if (lean_obj_tag(v_a_808_) == 0)
{
lean_object* v_a_812_; lean_object* v___x_814_; 
v_a_812_ = lean_ctor_get(v_a_808_, 0);
lean_inc(v_a_812_);
lean_dec_ref_known(v_a_808_, 1);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 0, v_a_812_);
v___x_814_ = v___x_810_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_a_812_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
return v___x_814_;
}
}
else
{
lean_object* v_a_816_; lean_object* v___x_817_; lean_object* v___x_818_; size_t v_sz_819_; size_t v___x_820_; lean_object* v___x_821_; 
lean_del_object(v___x_810_);
v_a_816_ = lean_ctor_get(v_a_808_, 0);
lean_inc(v_a_816_);
lean_dec_ref_known(v_a_808_, 1);
v___x_817_ = lean_box(0);
v___x_818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
lean_ctor_set(v___x_818_, 1, v_a_816_);
v_sz_819_ = lean_array_size(v_tail_806_);
v___x_820_ = ((size_t)0ULL);
v___x_821_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4_spec__6(v___x_795_, v_tail_806_, v_sz_819_, v___x_820_, v___x_818_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
if (lean_ptr_tag(v___x_821_) == 0)
{
lean_object* v_a_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_835_; 
v_a_822_ = lean_ctor_get(v___x_821_, 0);
v_isSharedCheck_835_ = !lean_is_exclusive(v___x_821_);
if (v_isSharedCheck_835_ == 0)
{
v___x_824_ = v___x_821_;
v_isShared_825_ = v_isSharedCheck_835_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_a_822_);
lean_dec(v___x_821_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_835_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v_fst_826_; 
v_fst_826_ = lean_ctor_get(v_a_822_, 0);
if (!lean_is_scalar(v_fst_826_))
{
lean_object* v_val_831_; lean_object* v___x_833_; 
lean_inc_ref(v_fst_826_);
lean_dec(v_a_822_);
v_val_831_ = lean_ctor_get(v_fst_826_, 0);
lean_inc(v_val_831_);
lean_dec_ref_known(v_fst_826_, 1);
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 0, v_val_831_);
v___x_833_ = v___x_824_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_val_831_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
else
{
lean_object* v_snd_827_; lean_object* v___x_829_; 
v_snd_827_ = lean_ctor_get(v_a_822_, 1);
lean_inc(v_snd_827_);
lean_dec(v_a_822_);
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 0, v_snd_827_);
v___x_829_ = v___x_824_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_snd_827_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
}
}
else
{
lean_object* v_a_836_; lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_843_; 
v_a_836_ = lean_ctor_get(v___x_821_, 0);
v_isSharedCheck_843_ = !lean_is_exclusive(v___x_821_);
if (v_isSharedCheck_843_ == 0)
{
v___x_838_ = v___x_821_;
v_isShared_839_ = v_isSharedCheck_843_;
goto v_resetjp_837_;
}
else
{
lean_inc(v_a_836_);
lean_dec(v___x_821_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_843_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_841_; 
if (v_isShared_839_ == 0)
{
v___x_841_ = v___x_838_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_a_836_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
}
}
}
}
}
}
else
{
lean_object* v_a_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_852_; 
v_a_845_ = lean_ctor_get(v___x_807_, 0);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_807_);
if (v_isSharedCheck_852_ == 0)
{
v___x_847_ = v___x_807_;
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_a_845_);
lean_dec(v___x_807_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_850_; 
if (v_isShared_848_ == 0)
{
v___x_850_ = v___x_847_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_a_845_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4___boxed(lean_object* v___x_853_, lean_object* v_t_854_, lean_object* v_init_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
uint8_t v___x_20370__boxed_863_; lean_object* v_res_864_; 
v___x_20370__boxed_863_ = lean_unbox(v___x_853_);
v_res_864_ = l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4(v___x_20370__boxed_863_, v_t_854_, v_init_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
lean_dec(v___y_861_);
lean_dec_ref(v___y_860_);
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec_ref(v_t_854_);
return v_res_864_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1(void){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__0));
v___x_867_ = l_Lean_stringToMessageData(v___x_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0(uint8_t v___x_868_, lean_object* v___x_869_, lean_object* v___x_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_){
_start:
{
lean_object* v___x_891_; 
v___x_891_ = l_Lean_MVarId_checkMaxShared(v___x_869_, v___x_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_);
if (lean_ptr_tag(v___x_891_) == 0)
{
lean_object* v_lctx_892_; lean_object* v_decls_893_; uint8_t v___x_894_; 
lean_dec_ref_known(v___x_891_, 1);
v_lctx_892_ = lean_ctor_get(v___y_873_, 2);
v_decls_893_ = lean_ctor_get(v_lctx_892_, 1);
v___x_894_ = l_Lean_PersistentArray_anyM___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__5(v___x_868_, v_decls_893_);
if (v___x_894_ == 0)
{
goto v___jp_878_;
}
else
{
lean_object* v___x_895_; lean_object* v___x_896_; 
v___x_895_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___closed__1);
v___x_896_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(v___x_895_, v___y_873_, v___y_874_, v___y_875_, v___y_876_);
if (lean_ptr_tag(v___x_896_) == 0)
{
lean_dec_ref_known(v___x_896_, 1);
goto v___jp_878_;
}
else
{
return v___x_896_;
}
}
}
else
{
return v___x_891_;
}
v___jp_878_:
{
lean_object* v_lctx_879_; lean_object* v_decls_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v_lctx_879_ = lean_ctor_get(v___y_873_, 2);
v_decls_880_ = lean_ctor_get(v_lctx_879_, 1);
v___x_881_ = lean_box(0);
v___x_882_ = l_Lean_PersistentArray_forIn___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__4(v___x_868_, v_decls_880_, v___x_881_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_);
if (lean_ptr_tag(v___x_882_) == 0)
{
lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_889_; 
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_882_);
if (v_isSharedCheck_889_ == 0)
{
lean_object* v_unused_890_; 
v_unused_890_ = lean_ctor_get(v___x_882_, 0);
lean_dec(v_unused_890_);
v___x_884_ = v___x_882_;
v_isShared_885_ = v_isSharedCheck_889_;
goto v_resetjp_883_;
}
else
{
lean_dec(v___x_882_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_889_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v___x_887_; 
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 0, v___x_881_);
v___x_887_ = v___x_884_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_881_);
v___x_887_ = v_reuseFailAlloc_888_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
return v___x_887_;
}
}
}
else
{
return v___x_882_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___boxed(lean_object* v___x_897_, lean_object* v___x_898_, lean_object* v___x_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_){
_start:
{
uint8_t v___x_20486__boxed_907_; lean_object* v_res_908_; 
v___x_20486__boxed_907_ = lean_unbox(v___x_897_);
v_res_908_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0(v___x_20486__boxed_907_, v___x_898_, v___x_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_);
lean_dec(v___y_905_);
lean_dec_ref(v___y_904_);
lean_dec(v___y_903_);
lean_dec_ref(v___y_902_);
lean_dec(v___y_901_);
lean_dec_ref(v___y_900_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8(uint8_t v___x_910_, lean_object* v_as_911_, size_t v_i_912_, size_t v_stop_913_, lean_object* v_b_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_){
_start:
{
uint8_t v___x_922_; 
v___x_922_ = lean_usize_dec_eq(v_i_912_, v_stop_913_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___f_926_; lean_object* v___x_927_; 
v___x_923_ = lean_array_uget_borrowed(v_as_911_, v_i_912_);
v___x_924_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___closed__0));
v___x_925_ = lean_box(v___x_910_);
lean_inc_n(v___x_923_, 2);
v___f_926_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___lam__0___boxed), 10, 3);
lean_closure_set(v___f_926_, 0, v___x_925_);
lean_closure_set(v___f_926_, 1, v___x_923_);
lean_closure_set(v___f_926_, 2, v___x_924_);
v___x_927_ = l_Lean_MVarId_withContext___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__7___redArg(v___x_923_, v___f_926_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
if (lean_ptr_tag(v___x_927_) == 0)
{
lean_object* v_a_928_; size_t v___x_929_; size_t v___x_930_; 
v_a_928_ = lean_ctor_get(v___x_927_, 0);
lean_inc(v_a_928_);
lean_dec_ref_known(v___x_927_, 1);
v___x_929_ = ((size_t)1ULL);
v___x_930_ = lean_usize_add(v_i_912_, v___x_929_);
v_i_912_ = v___x_930_;
v_b_914_ = v_a_928_;
goto _start;
}
else
{
return v___x_927_;
}
}
else
{
lean_object* v___x_932_; 
v___x_932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_932_, 0, v_b_914_);
return v___x_932_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8___boxed(lean_object* v___x_933_, lean_object* v_as_934_, lean_object* v_i_935_, lean_object* v_stop_936_, lean_object* v_b_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
uint8_t v___x_20556__boxed_945_; size_t v_i_boxed_946_; size_t v_stop_boxed_947_; lean_object* v_res_948_; 
v___x_20556__boxed_945_ = lean_unbox(v___x_933_);
v_i_boxed_946_ = lean_unbox_usize(v_i_935_);
lean_dec(v_i_935_);
v_stop_boxed_947_ = lean_unbox_usize(v_stop_936_);
lean_dec(v_stop_936_);
v_res_948_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8(v___x_20556__boxed_945_, v_as_934_, v_i_boxed_946_, v_stop_boxed_947_, v_b_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_941_);
lean_dec_ref(v___y_940_);
lean_dec(v___y_939_);
lean_dec_ref(v___y_938_);
lean_dec_ref(v_as_934_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2(lean_object* v___x_949_, lean_object* v___x_950_, uint8_t v___x_951_, lean_object* v_holes_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_960_ = lean_box(0);
v___x_961_ = lean_nat_dec_lt(v___x_949_, v___x_950_);
if (v___x_961_ == 0)
{
lean_object* v___x_962_; 
v___x_962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_962_, 0, v___x_960_);
return v___x_962_;
}
else
{
size_t v___x_963_; size_t v___x_964_; lean_object* v___x_965_; 
v___x_963_ = ((size_t)0ULL);
v___x_964_ = lean_usize_of_nat(v___x_950_);
v___x_965_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__8(v___x_951_, v_holes_952_, v___x_963_, v___x_964_, v___x_960_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
return v___x_965_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2___boxed(lean_object* v___x_966_, lean_object* v___x_967_, lean_object* v___x_968_, lean_object* v_holes_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
uint8_t v___x_20606__boxed_977_; lean_object* v_res_978_; 
v___x_20606__boxed_977_ = lean_unbox(v___x_968_);
v_res_978_ = l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2(v___x_966_, v___x_967_, v___x_20606__boxed_977_, v_holes_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
lean_dec(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
lean_dec_ref(v_holes_969_);
lean_dec(v___x_967_);
lean_dec(v___x_966_);
return v_res_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(lean_object* v_msg_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
lean_object* v_ref_985_; lean_object* v___x_986_; lean_object* v_a_987_; lean_object* v___x_989_; uint8_t v_isShared_990_; uint8_t v_isSharedCheck_995_; 
v_ref_985_ = lean_ctor_get(v___y_982_, 2);
v___x_986_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6_spec__11(v_msg_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_);
v_a_987_ = lean_ctor_get(v___x_986_, 0);
v_isSharedCheck_995_ = !lean_is_exclusive(v___x_986_);
if (v_isSharedCheck_995_ == 0)
{
v___x_989_ = v___x_986_;
v_isShared_990_ = v_isSharedCheck_995_;
goto v_resetjp_988_;
}
else
{
lean_inc(v_a_987_);
lean_dec(v___x_986_);
v___x_989_ = lean_box(0);
v_isShared_990_ = v_isSharedCheck_995_;
goto v_resetjp_988_;
}
v_resetjp_988_:
{
lean_object* v___x_991_; lean_object* v___x_993_; 
lean_inc(v_ref_985_);
v___x_991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_991_, 0, v_ref_985_);
lean_ctor_set(v___x_991_, 1, v_a_987_);
if (v_isShared_990_ == 0)
{
lean_ctor_set_tag(v___x_989_, 1);
lean_ctor_set(v___x_989_, 0, v___x_991_);
v___x_993_ = v___x_989_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_994_; 
v_reuseFailAlloc_994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_994_, 0, v___x_991_);
v___x_993_ = v_reuseFailAlloc_994_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
return v___x_993_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg___boxed(lean_object* v_msg_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_){
_start:
{
lean_object* v_res_1002_; 
v_res_1002_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(v_msg_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17___redArg(lean_object* v_x_1003_, lean_object* v_x_1004_, lean_object* v_x_1005_, lean_object* v_x_1006_){
_start:
{
lean_object* v_ks_1007_; lean_object* v_vs_1008_; lean_object* v___x_1010_; uint8_t v_isShared_1011_; uint8_t v_isSharedCheck_1032_; 
v_ks_1007_ = lean_ctor_get(v_x_1003_, 0);
v_vs_1008_ = lean_ctor_get(v_x_1003_, 1);
v_isSharedCheck_1032_ = !lean_is_exclusive(v_x_1003_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1010_ = v_x_1003_;
v_isShared_1011_ = v_isSharedCheck_1032_;
goto v_resetjp_1009_;
}
else
{
lean_inc(v_vs_1008_);
lean_inc(v_ks_1007_);
lean_dec(v_x_1003_);
v___x_1010_ = lean_box(0);
v_isShared_1011_ = v_isSharedCheck_1032_;
goto v_resetjp_1009_;
}
v_resetjp_1009_:
{
lean_object* v___x_1012_; uint8_t v___x_1013_; 
v___x_1012_ = lean_array_get_size(v_ks_1007_);
v___x_1013_ = lean_nat_dec_lt(v_x_1004_, v___x_1012_);
if (v___x_1013_ == 0)
{
lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1017_; 
lean_dec(v_x_1004_);
v___x_1014_ = lean_array_push(v_ks_1007_, v_x_1005_);
v___x_1015_ = lean_array_push(v_vs_1008_, v_x_1006_);
if (v_isShared_1011_ == 0)
{
lean_ctor_set(v___x_1010_, 1, v___x_1015_);
lean_ctor_set(v___x_1010_, 0, v___x_1014_);
v___x_1017_ = v___x_1010_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_1014_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v___x_1015_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
else
{
lean_object* v_k_x27_1019_; uint8_t v___x_1020_; 
v_k_x27_1019_ = lean_array_fget_borrowed(v_ks_1007_, v_x_1004_);
v___x_1020_ = l_Lean_instBEqMVarId_beq(v_x_1005_, v_k_x27_1019_);
if (v___x_1020_ == 0)
{
lean_object* v___x_1022_; 
if (v_isShared_1011_ == 0)
{
v___x_1022_ = v___x_1010_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_ks_1007_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v_vs_1008_);
v___x_1022_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1023_ = lean_unsigned_to_nat(1u);
v___x_1024_ = lean_nat_add(v_x_1004_, v___x_1023_);
lean_dec(v_x_1004_);
v_x_1003_ = v___x_1022_;
v_x_1004_ = v___x_1024_;
goto _start;
}
}
else
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1030_; 
v___x_1027_ = lean_array_fset(v_ks_1007_, v_x_1004_, v_x_1005_);
v___x_1028_ = lean_array_fset(v_vs_1008_, v_x_1004_, v_x_1006_);
lean_dec(v_x_1004_);
if (v_isShared_1011_ == 0)
{
lean_ctor_set(v___x_1010_, 1, v___x_1028_);
lean_ctor_set(v___x_1010_, 0, v___x_1027_);
v___x_1030_ = v___x_1010_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v___x_1027_);
lean_ctor_set(v_reuseFailAlloc_1031_, 1, v___x_1028_);
v___x_1030_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
return v___x_1030_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12___redArg(lean_object* v_n_1033_, lean_object* v_k_1034_, lean_object* v_v_1035_){
_start:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1036_ = lean_unsigned_to_nat(0u);
v___x_1037_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17___redArg(v_n_1033_, v___x_1036_, v_k_1034_, v_v_1035_);
return v___x_1037_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1038_; 
v___x_1038_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(lean_object* v_x_1039_, size_t v_x_1040_, size_t v_x_1041_, lean_object* v_x_1042_, lean_object* v_x_1043_){
_start:
{
if (lean_ptr_tag(v_x_1039_) == 0)
{
lean_object* v_es_1044_; size_t v___x_1045_; size_t v___x_1046_; lean_object* v_j_1047_; lean_object* v___x_1048_; uint8_t v___x_1049_; 
v_es_1044_ = lean_ctor_get(v_x_1039_, 0);
v___x_1045_ = ((size_t)31ULL);
v___x_1046_ = lean_usize_land(v_x_1040_, v___x_1045_);
v_j_1047_ = lean_usize_to_nat(v___x_1046_);
v___x_1048_ = lean_array_get_size(v_es_1044_);
v___x_1049_ = lean_nat_dec_lt(v_j_1047_, v___x_1048_);
if (v___x_1049_ == 0)
{
lean_dec(v_j_1047_);
lean_dec(v_x_1043_);
lean_dec(v_x_1042_);
return v_x_1039_;
}
else
{
lean_object* v___x_1051_; uint8_t v_isShared_1052_; uint8_t v_isSharedCheck_1089_; 
lean_inc_ref(v_es_1044_);
v_isSharedCheck_1089_ = !lean_is_exclusive(v_x_1039_);
if (v_isSharedCheck_1089_ == 0)
{
lean_object* v_unused_1090_; 
v_unused_1090_ = lean_ctor_get(v_x_1039_, 0);
lean_dec(v_unused_1090_);
v___x_1051_ = v_x_1039_;
v_isShared_1052_ = v_isSharedCheck_1089_;
goto v_resetjp_1050_;
}
else
{
lean_dec(v_x_1039_);
v___x_1051_ = lean_box(0);
v_isShared_1052_ = v_isSharedCheck_1089_;
goto v_resetjp_1050_;
}
v_resetjp_1050_:
{
lean_object* v_xs_1053_; lean_object* v_v_1054_; lean_object* v___x_1055_; lean_object* v_xs_x27_1056_; lean_object* v___y_1058_; 
v_xs_1053_ = lean_ensure_exclusive_array(v_es_1044_);
v_v_1054_ = lean_array_fget_borrowed(v_xs_1053_, v_j_1047_);
v___x_1055_ = lean_box(0);
v_xs_x27_1056_ = lean_array_fset_exclusive_no_dec(v_xs_1053_, v_j_1047_, v___x_1055_);
switch(lean_obj_tag(v_v_1054_))
{
case 0:
{
lean_object* v_key_1063_; lean_object* v_val_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1074_; 
v_key_1063_ = lean_ctor_get(v_v_1054_, 0);
v_val_1064_ = lean_ctor_get(v_v_1054_, 1);
v_isSharedCheck_1074_ = !lean_is_exclusive(v_v_1054_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1066_ = v_v_1054_;
v_isShared_1067_ = v_isSharedCheck_1074_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_val_1064_);
lean_inc(v_key_1063_);
lean_dec(v_v_1054_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1074_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
uint8_t v___x_1068_; 
v___x_1068_ = l_Lean_instBEqMVarId_beq(v_x_1042_, v_key_1063_);
if (v___x_1068_ == 0)
{
lean_object* v___x_1069_; lean_object* v___x_1070_; 
lean_del_object(v___x_1066_);
v___x_1069_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1063_, v_val_1064_, v_x_1042_, v_x_1043_);
v___x_1070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1069_);
v___y_1058_ = v___x_1070_;
goto v___jp_1057_;
}
else
{
lean_object* v___x_1072_; 
lean_dec(v_val_1064_);
lean_dec(v_key_1063_);
if (v_isShared_1067_ == 0)
{
lean_ctor_set(v___x_1066_, 1, v_x_1043_);
lean_ctor_set(v___x_1066_, 0, v_x_1042_);
v___x_1072_ = v___x_1066_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v_x_1042_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v_x_1043_);
v___x_1072_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
v___y_1058_ = v___x_1072_;
goto v___jp_1057_;
}
}
}
}
case 1:
{
lean_object* v_node_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1087_; 
v_node_1075_ = lean_ctor_get(v_v_1054_, 0);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_v_1054_);
if (v_isSharedCheck_1087_ == 0)
{
v___x_1077_ = v_v_1054_;
v_isShared_1078_ = v_isSharedCheck_1087_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_node_1075_);
lean_dec(v_v_1054_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1087_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
size_t v___x_1079_; size_t v___x_1080_; size_t v___x_1081_; size_t v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1085_; 
v___x_1079_ = ((size_t)5ULL);
v___x_1080_ = lean_usize_shift_right(v_x_1040_, v___x_1079_);
v___x_1081_ = ((size_t)1ULL);
v___x_1082_ = lean_usize_add(v_x_1041_, v___x_1081_);
v___x_1083_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_node_1075_, v___x_1080_, v___x_1082_, v_x_1042_, v_x_1043_);
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 0, v___x_1083_);
v___x_1085_ = v___x_1077_;
goto v_reusejp_1084_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v___x_1083_);
v___x_1085_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1084_;
}
v_reusejp_1084_:
{
v___y_1058_ = v___x_1085_;
goto v___jp_1057_;
}
}
}
case 2:
{
lean_object* v___x_1088_; 
v___x_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1088_, 0, v_x_1042_);
lean_ctor_set(v___x_1088_, 1, v_x_1043_);
v___y_1058_ = v___x_1088_;
goto v___jp_1057_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1057_:
{
lean_object* v___x_1059_; lean_object* v___x_1061_; 
v___x_1059_ = lean_array_fset(v_xs_x27_1056_, v_j_1047_, v___y_1058_);
lean_dec(v_j_1047_);
if (v_isShared_1052_ == 0)
{
lean_ctor_set(v___x_1051_, 0, v___x_1059_);
v___x_1061_ = v___x_1051_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v___x_1059_);
v___x_1061_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
return v___x_1061_;
}
}
}
}
}
else
{
lean_object* v_ks_1091_; lean_object* v_vs_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1110_; 
v_ks_1091_ = lean_ctor_get(v_x_1039_, 0);
v_vs_1092_ = lean_ctor_get(v_x_1039_, 1);
v_isSharedCheck_1110_ = !lean_is_exclusive(v_x_1039_);
if (v_isSharedCheck_1110_ == 0)
{
v___x_1094_ = v_x_1039_;
v_isShared_1095_ = v_isSharedCheck_1110_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_vs_1092_);
lean_inc(v_ks_1091_);
lean_dec(v_x_1039_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1110_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
lean_object* v___x_1097_; 
if (v_isShared_1095_ == 0)
{
v___x_1097_ = v___x_1094_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1109_; 
v_reuseFailAlloc_1109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1109_, 0, v_ks_1091_);
lean_ctor_set(v_reuseFailAlloc_1109_, 1, v_vs_1092_);
v___x_1097_ = v_reuseFailAlloc_1109_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
lean_object* v_newNode_1098_; size_t v___x_1099_; uint8_t v___x_1100_; 
v_newNode_1098_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12___redArg(v___x_1097_, v_x_1042_, v_x_1043_);
v___x_1099_ = ((size_t)7ULL);
v___x_1100_ = lean_usize_dec_le(v___x_1099_, v_x_1041_);
if (v___x_1100_ == 0)
{
lean_object* v___x_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1101_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1098_);
v___x_1102_ = lean_unsigned_to_nat(4u);
v___x_1103_ = lean_nat_dec_lt(v___x_1101_, v___x_1102_);
lean_dec(v___x_1101_);
if (v___x_1103_ == 0)
{
lean_object* v_ks_1104_; lean_object* v_vs_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
v_ks_1104_ = lean_ctor_get(v_newNode_1098_, 0);
lean_inc_ref(v_ks_1104_);
v_vs_1105_ = lean_ctor_get(v_newNode_1098_, 1);
lean_inc_ref(v_vs_1105_);
lean_dec_ref(v_newNode_1098_);
v___x_1106_ = lean_unsigned_to_nat(0u);
v___x_1107_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___closed__0);
v___x_1108_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg(v_x_1041_, v_ks_1104_, v_vs_1105_, v___x_1106_, v___x_1107_);
lean_dec_ref(v_vs_1105_);
lean_dec_ref(v_ks_1104_);
return v___x_1108_;
}
else
{
return v_newNode_1098_;
}
}
else
{
return v_newNode_1098_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg(size_t v_depth_1111_, lean_object* v_keys_1112_, lean_object* v_vals_1113_, lean_object* v_i_1114_, lean_object* v_entries_1115_){
_start:
{
lean_object* v___x_1116_; uint8_t v___x_1117_; 
v___x_1116_ = lean_array_get_size(v_keys_1112_);
v___x_1117_ = lean_nat_dec_lt(v_i_1114_, v___x_1116_);
if (v___x_1117_ == 0)
{
lean_dec(v_i_1114_);
return v_entries_1115_;
}
else
{
lean_object* v_k_1118_; lean_object* v_v_1119_; uint64_t v___x_1120_; size_t v_h_1121_; size_t v___x_1122_; lean_object* v___x_1123_; size_t v___x_1124_; size_t v___x_1125_; size_t v___x_1126_; size_t v_h_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v_k_1118_ = lean_array_fget_borrowed(v_keys_1112_, v_i_1114_);
v_v_1119_ = lean_array_fget_borrowed(v_vals_1113_, v_i_1114_);
v___x_1120_ = l_Lean_instHashableMVarId_hash(v_k_1118_);
v_h_1121_ = lean_uint64_to_usize(v___x_1120_);
v___x_1122_ = ((size_t)5ULL);
v___x_1123_ = lean_unsigned_to_nat(1u);
v___x_1124_ = ((size_t)1ULL);
v___x_1125_ = lean_usize_sub(v_depth_1111_, v___x_1124_);
v___x_1126_ = lean_usize_mul(v___x_1122_, v___x_1125_);
v_h_1127_ = lean_usize_shift_right(v_h_1121_, v___x_1126_);
v___x_1128_ = lean_nat_add(v_i_1114_, v___x_1123_);
lean_dec(v_i_1114_);
lean_inc(v_v_1119_);
lean_inc(v_k_1118_);
v___x_1129_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_entries_1115_, v_h_1127_, v_depth_1111_, v_k_1118_, v_v_1119_);
v_i_1114_ = v___x_1128_;
v_entries_1115_ = v___x_1129_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg___boxed(lean_object* v_depth_1131_, lean_object* v_keys_1132_, lean_object* v_vals_1133_, lean_object* v_i_1134_, lean_object* v_entries_1135_){
_start:
{
size_t v_depth_boxed_1136_; lean_object* v_res_1137_; 
v_depth_boxed_1136_ = lean_unbox_usize(v_depth_1131_);
lean_dec(v_depth_1131_);
v_res_1137_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg(v_depth_boxed_1136_, v_keys_1132_, v_vals_1133_, v_i_1134_, v_entries_1135_);
lean_dec_ref(v_vals_1133_);
lean_dec_ref(v_keys_1132_);
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_x_1138_, lean_object* v_x_1139_, lean_object* v_x_1140_, lean_object* v_x_1141_, lean_object* v_x_1142_){
_start:
{
size_t v_x_20759__boxed_1143_; size_t v_x_20760__boxed_1144_; lean_object* v_res_1145_; 
v_x_20759__boxed_1143_ = lean_unbox_usize(v_x_1139_);
lean_dec(v_x_1139_);
v_x_20760__boxed_1144_ = lean_unbox_usize(v_x_1140_);
lean_dec(v_x_1140_);
v_res_1145_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_x_1138_, v_x_20759__boxed_1143_, v_x_20760__boxed_1144_, v_x_1141_, v_x_1142_);
return v_res_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2___redArg(lean_object* v_x_1146_, lean_object* v_x_1147_, lean_object* v_x_1148_){
_start:
{
uint64_t v___x_1149_; size_t v___x_1150_; size_t v___x_1151_; lean_object* v___x_1152_; 
v___x_1149_ = l_Lean_instHashableMVarId_hash(v_x_1147_);
v___x_1150_ = lean_uint64_to_usize(v___x_1149_);
v___x_1151_ = ((size_t)1ULL);
v___x_1152_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_x_1146_, v___x_1150_, v___x_1151_, v_x_1147_, v_x_1148_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(lean_object* v_mvarId_1153_, lean_object* v_val_1154_, lean_object* v___y_1155_){
_start:
{
lean_object* v___x_1157_; lean_object* v_mctx_1158_; lean_object* v_cache_1159_; lean_object* v_zetaDeltaFVarIds_1160_; lean_object* v_postponed_1161_; lean_object* v_diag_1162_; lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1191_; 
v___x_1157_ = lean_st_ref_take(v___y_1155_);
v_mctx_1158_ = lean_ctor_get(v___x_1157_, 0);
v_cache_1159_ = lean_ctor_get(v___x_1157_, 1);
v_zetaDeltaFVarIds_1160_ = lean_ctor_get(v___x_1157_, 2);
v_postponed_1161_ = lean_ctor_get(v___x_1157_, 3);
v_diag_1162_ = lean_ctor_get(v___x_1157_, 4);
v_isSharedCheck_1191_ = !lean_is_exclusive(v___x_1157_);
if (v_isSharedCheck_1191_ == 0)
{
v___x_1164_ = v___x_1157_;
v_isShared_1165_ = v_isSharedCheck_1191_;
goto v_resetjp_1163_;
}
else
{
lean_inc(v_diag_1162_);
lean_inc(v_postponed_1161_);
lean_inc(v_zetaDeltaFVarIds_1160_);
lean_inc(v_cache_1159_);
lean_inc(v_mctx_1158_);
lean_dec(v___x_1157_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1191_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v_depth_1166_; lean_object* v_levelAssignDepth_1167_; lean_object* v_lmvarCounter_1168_; lean_object* v_mvarCounter_1169_; lean_object* v_lDecls_1170_; lean_object* v_decls_1171_; lean_object* v_userNames_1172_; lean_object* v_lAssignment_1173_; lean_object* v_eAssignment_1174_; lean_object* v_dAssignment_1175_; lean_object* v_instanceTypedMVars_1176_; lean_object* v___x_1178_; uint8_t v_isShared_1179_; uint8_t v_isSharedCheck_1190_; 
v_depth_1166_ = lean_ctor_get(v_mctx_1158_, 0);
v_levelAssignDepth_1167_ = lean_ctor_get(v_mctx_1158_, 1);
v_lmvarCounter_1168_ = lean_ctor_get(v_mctx_1158_, 2);
v_mvarCounter_1169_ = lean_ctor_get(v_mctx_1158_, 3);
v_lDecls_1170_ = lean_ctor_get(v_mctx_1158_, 4);
v_decls_1171_ = lean_ctor_get(v_mctx_1158_, 5);
v_userNames_1172_ = lean_ctor_get(v_mctx_1158_, 6);
v_lAssignment_1173_ = lean_ctor_get(v_mctx_1158_, 7);
v_eAssignment_1174_ = lean_ctor_get(v_mctx_1158_, 8);
v_dAssignment_1175_ = lean_ctor_get(v_mctx_1158_, 9);
v_instanceTypedMVars_1176_ = lean_ctor_get(v_mctx_1158_, 10);
v_isSharedCheck_1190_ = !lean_is_exclusive(v_mctx_1158_);
if (v_isSharedCheck_1190_ == 0)
{
v___x_1178_ = v_mctx_1158_;
v_isShared_1179_ = v_isSharedCheck_1190_;
goto v_resetjp_1177_;
}
else
{
lean_inc(v_instanceTypedMVars_1176_);
lean_inc(v_dAssignment_1175_);
lean_inc(v_eAssignment_1174_);
lean_inc(v_lAssignment_1173_);
lean_inc(v_userNames_1172_);
lean_inc(v_decls_1171_);
lean_inc(v_lDecls_1170_);
lean_inc(v_mvarCounter_1169_);
lean_inc(v_lmvarCounter_1168_);
lean_inc(v_levelAssignDepth_1167_);
lean_inc(v_depth_1166_);
lean_dec(v_mctx_1158_);
v___x_1178_ = lean_box(0);
v_isShared_1179_ = v_isSharedCheck_1190_;
goto v_resetjp_1177_;
}
v_resetjp_1177_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1183_; 
v___x_1180_ = lean_box(0);
v___x_1181_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2___redArg(v_eAssignment_1174_, v_mvarId_1153_, v_val_1154_);
if (v_isShared_1179_ == 0)
{
lean_ctor_set(v___x_1178_, 8, v___x_1181_);
v___x_1183_ = v___x_1178_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v_depth_1166_);
lean_ctor_set(v_reuseFailAlloc_1189_, 1, v_levelAssignDepth_1167_);
lean_ctor_set(v_reuseFailAlloc_1189_, 2, v_lmvarCounter_1168_);
lean_ctor_set(v_reuseFailAlloc_1189_, 3, v_mvarCounter_1169_);
lean_ctor_set(v_reuseFailAlloc_1189_, 4, v_lDecls_1170_);
lean_ctor_set(v_reuseFailAlloc_1189_, 5, v_decls_1171_);
lean_ctor_set(v_reuseFailAlloc_1189_, 6, v_userNames_1172_);
lean_ctor_set(v_reuseFailAlloc_1189_, 7, v_lAssignment_1173_);
lean_ctor_set(v_reuseFailAlloc_1189_, 8, v___x_1181_);
lean_ctor_set(v_reuseFailAlloc_1189_, 9, v_dAssignment_1175_);
lean_ctor_set(v_reuseFailAlloc_1189_, 10, v_instanceTypedMVars_1176_);
v___x_1183_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
lean_object* v___x_1185_; 
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 0, v___x_1183_);
v___x_1185_ = v___x_1164_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v___x_1183_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v_cache_1159_);
lean_ctor_set(v_reuseFailAlloc_1188_, 2, v_zetaDeltaFVarIds_1160_);
lean_ctor_set(v_reuseFailAlloc_1188_, 3, v_postponed_1161_);
lean_ctor_set(v_reuseFailAlloc_1188_, 4, v_diag_1162_);
v___x_1185_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1186_ = lean_st_ref_put(v___y_1155_, v___x_1185_);
v___x_1187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1180_);
return v___x_1187_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg___boxed(lean_object* v_mvarId_1192_, lean_object* v_val_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
lean_object* v_res_1196_; 
v_res_1196_ = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(v_mvarId_1192_, v_val_1193_, v___y_1194_);
lean_dec(v___y_1194_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1(lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_){
_start:
{
if (!lean_is_scalar(v_a_1198_))
{
lean_object* v_head_1201_; lean_object* v_tail_1202_; lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1212_; 
v_head_1201_ = lean_ctor_get(v_a_1198_, 0);
v_tail_1202_ = lean_ctor_get(v_a_1198_, 1);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_a_1198_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1204_ = v_a_1198_;
v_isShared_1205_ = v_isSharedCheck_1212_;
goto v_resetjp_1203_;
}
else
{
lean_inc(v_tail_1202_);
lean_inc(v_head_1201_);
lean_dec(v_a_1198_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1212_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v_toGoalState_1206_; lean_object* v___x_1207_; lean_object* v___x_1209_; 
v_toGoalState_1206_ = lean_ctor_get(v_a_1197_, 0);
lean_inc_ref(v_toGoalState_1206_);
v___x_1207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1207_, 0, v_toGoalState_1206_);
lean_ctor_set(v___x_1207_, 1, v_head_1201_);
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 1, v_a_1199_);
lean_ctor_set(v___x_1204_, 0, v___x_1207_);
v___x_1209_ = v___x_1204_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1207_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_a_1199_);
v___x_1209_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
v_a_1198_ = v_tail_1202_;
v_a_1199_ = v___x_1209_;
goto _start;
}
}
}
else
{
lean_object* v___x_1200_; 
v___x_1200_ = l_List_reverse___redArg(v_a_1199_);
return v___x_1200_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1___boxed(lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_){
_start:
{
lean_object* v_res_1216_; 
v_res_1216_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1(v_a_1213_, v_a_1214_, v_a_1215_);
lean_dec_ref(v_a_1213_);
return v_res_1216_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1(void){
_start:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = ((lean_object*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__0));
v___x_1219_ = l_Lean_stringToMessageData(v___x_1218_);
return v___x_1219_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3(void){
_start:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = ((lean_object*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__2));
v___x_1222_ = l_Lean_stringToMessageData(v___x_1221_);
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm(lean_object* v_e_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_){
_start:
{
lean_object* v___x_1233_; 
v___x_1233_ = l_Lean_Elab_Tactic_Grind_getMainGoal___redArg(v_a_1225_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
if (lean_ptr_tag(v___x_1233_) == 0)
{
lean_object* v_a_1234_; lean_object* v___x_1235_; 
v_a_1234_ = lean_ctor_get(v___x_1233_, 0);
lean_inc(v_a_1234_);
lean_dec_ref_known(v___x_1233_, 1);
v___x_1235_ = l_Lean_Elab_RawTerm_rawStxParser(v_e_1223_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
if (lean_ptr_tag(v___x_1235_) == 0)
{
lean_object* v_a_1236_; lean_object* v___x_1237_; uint8_t v_transparency_1238_; lean_object* v___x_1239_; lean_object* v___f_1240_; lean_object* v___x_1241_; 
v_a_1236_ = lean_ctor_get(v___x_1235_, 0);
lean_inc(v_a_1236_);
lean_dec_ref_known(v___x_1235_, 1);
v___x_1237_ = l_Lean_Meta_Context_config(v_a_1228_);
v_transparency_1238_ = lean_ctor_get_uint8(v___x_1237_, 9);
lean_dec_ref(v___x_1237_);
v___x_1239_ = lean_box(v_transparency_1238_);
lean_inc(v_a_1234_);
v___f_1240_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__1___boxed), 10, 3);
lean_closure_set(v___f_1240_, 0, v_a_1234_);
lean_closure_set(v___f_1240_, 1, v_a_1236_);
lean_closure_set(v___f_1240_, 2, v___x_1239_);
v___x_1241_ = l_Lean_Elab_Tactic_Grind_liftSymM___redArg(v___f_1240_, v_a_1224_, v_a_1225_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
if (lean_ptr_tag(v___x_1241_) == 0)
{
lean_object* v_a_1242_; lean_object* v_expr_1243_; lean_object* v_holes_1244_; lean_object* v_tacHoles_1245_; lean_object* v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v___x_1256_; 
v_a_1242_ = lean_ctor_get(v___x_1241_, 0);
lean_inc(v_a_1242_);
lean_dec_ref_known(v___x_1241_, 1);
v_expr_1243_ = lean_ctor_get(v_a_1242_, 0);
lean_inc_ref(v_expr_1243_);
v_holes_1244_ = lean_ctor_get(v_a_1242_, 1);
lean_inc_ref(v_holes_1244_);
v_tacHoles_1245_ = lean_ctor_get(v_a_1242_, 2);
lean_inc_ref(v_tacHoles_1245_);
lean_dec(v_a_1242_);
v___x_1256_ = l_Lean_Elab_RawTerm_runTacHoles(v_tacHoles_1245_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
lean_dec_ref(v_tacHoles_1245_);
if (lean_ptr_tag(v___x_1256_) == 0)
{
lean_object* v___x_1257_; 
lean_dec_ref_known(v___x_1256_, 1);
lean_inc_ref(v_expr_1243_);
v___x_1257_ = lean_infer_type(v_expr_1243_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
if (lean_ptr_tag(v___x_1257_) == 0)
{
lean_object* v_a_1258_; lean_object* v_mvarId_1259_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1263_; lean_object* v___y_1264_; lean_object* v___y_1265_; lean_object* v___y_1266_; lean_object* v___y_1267_; lean_object* v___y_1268_; lean_object* v___x_1278_; 
v_a_1258_ = lean_ctor_get(v___x_1257_, 0);
lean_inc(v_a_1258_);
lean_dec_ref_known(v___x_1257_, 1);
v_mvarId_1259_ = lean_ctor_get(v_a_1234_, 1);
lean_inc(v_mvarId_1259_);
v___x_1278_ = l_Lean_MVarId_getType(v_mvarId_1259_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
if (lean_ptr_tag(v___x_1278_) == 0)
{
lean_object* v_a_1279_; lean_object* v___x_1280_; 
v_a_1279_ = lean_ctor_get(v___x_1278_, 0);
lean_inc(v_a_1279_);
lean_dec_ref_known(v___x_1278_, 1);
v___x_1280_ = l_Lean_Meta_isExprDefEq(v_a_1258_, v_a_1279_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
if (lean_ptr_tag(v___x_1280_) == 0)
{
lean_object* v_a_1281_; uint8_t v___x_1282_; 
v_a_1281_ = lean_ctor_get(v___x_1280_, 0);
lean_inc(v_a_1281_);
lean_dec_ref_known(v___x_1280_, 1);
v___x_1282_ = lean_unbox(v_a_1281_);
lean_dec(v_a_1281_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1284_; uint8_t v_isShared_1285_; uint8_t v_isSharedCheck_1316_; 
lean_inc(v_mvarId_1259_);
lean_dec_ref(v_holes_1244_);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_a_1234_);
if (v_isSharedCheck_1316_ == 0)
{
lean_object* v_unused_1317_; lean_object* v_unused_1318_; 
v_unused_1317_ = lean_ctor_get(v_a_1234_, 1);
lean_dec(v_unused_1317_);
v_unused_1318_ = lean_ctor_get(v_a_1234_, 0);
lean_dec(v_unused_1318_);
v___x_1284_ = v_a_1234_;
v_isShared_1285_ = v_isSharedCheck_1316_;
goto v_resetjp_1283_;
}
else
{
lean_dec(v_a_1234_);
v___x_1284_ = lean_box(0);
v_isShared_1285_ = v_isSharedCheck_1316_;
goto v_resetjp_1283_;
}
v_resetjp_1283_:
{
lean_object* v___x_1286_; 
v___x_1286_ = lean_infer_type(v_expr_1243_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
if (lean_ptr_tag(v___x_1286_) == 0)
{
lean_object* v_a_1287_; lean_object* v___x_1288_; 
v_a_1287_ = lean_ctor_get(v___x_1286_, 0);
lean_inc(v_a_1287_);
lean_dec_ref_known(v___x_1286_, 1);
v___x_1288_ = l_Lean_MVarId_getType(v_mvarId_1259_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
if (lean_ptr_tag(v___x_1288_) == 0)
{
lean_object* v_a_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1293_; 
v_a_1289_ = lean_ctor_get(v___x_1288_, 0);
lean_inc(v_a_1289_);
lean_dec_ref_known(v___x_1288_, 1);
v___x_1290_ = lean_obj_once(&l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1, &l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1_once, _init_l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__1);
v___x_1291_ = l_Lean_indentExpr(v_a_1287_);
if (v_isShared_1285_ == 0)
{
lean_ctor_set_tag(v___x_1284_, 8);
lean_ctor_set(v___x_1284_, 1, v___x_1291_);
lean_ctor_set(v___x_1284_, 0, v___x_1290_);
v___x_1293_ = v___x_1284_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1299_; 
v_reuseFailAlloc_1299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1299_, 0, v___x_1290_);
lean_ctor_set(v_reuseFailAlloc_1299_, 1, v___x_1291_);
v___x_1293_ = v_reuseFailAlloc_1299_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1294_ = lean_obj_once(&l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3, &l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3_once, _init_l_Lean_Elab_Tactic_Grind_refineRawTerm___closed__3);
v___x_1295_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1293_);
lean_ctor_set(v___x_1295_, 1, v___x_1294_);
v___x_1296_ = l_Lean_indentExpr(v_a_1289_);
v___x_1297_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1295_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
v___x_1298_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(v___x_1297_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_);
return v___x_1298_;
}
}
else
{
lean_object* v_a_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1307_; 
lean_dec(v_a_1287_);
lean_del_object(v___x_1284_);
v_a_1300_ = lean_ctor_get(v___x_1288_, 0);
v_isSharedCheck_1307_ = !lean_is_exclusive(v___x_1288_);
if (v_isSharedCheck_1307_ == 0)
{
v___x_1302_ = v___x_1288_;
v_isShared_1303_ = v_isSharedCheck_1307_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_a_1300_);
lean_dec(v___x_1288_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1307_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1305_; 
if (v_isShared_1303_ == 0)
{
v___x_1305_ = v___x_1302_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v_a_1300_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
}
else
{
lean_object* v_a_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1315_; 
lean_del_object(v___x_1284_);
lean_dec(v_mvarId_1259_);
v_a_1308_ = lean_ctor_get(v___x_1286_, 0);
v_isSharedCheck_1315_ = !lean_is_exclusive(v___x_1286_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1310_ = v___x_1286_;
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_a_1308_);
lean_dec(v___x_1286_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1313_; 
if (v_isShared_1311_ == 0)
{
v___x_1313_ = v___x_1310_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v_a_1308_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
return v___x_1313_;
}
}
}
}
}
else
{
v___y_1261_ = v_a_1224_;
v___y_1262_ = v_a_1225_;
v___y_1263_ = v_a_1226_;
v___y_1264_ = v_a_1227_;
v___y_1265_ = v_a_1228_;
v___y_1266_ = v_a_1229_;
v___y_1267_ = v_a_1230_;
v___y_1268_ = v_a_1231_;
goto v___jp_1260_;
}
}
else
{
lean_object* v_a_1319_; lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1326_; 
lean_dec_ref(v_holes_1244_);
lean_dec_ref(v_expr_1243_);
lean_dec(v_a_1234_);
v_a_1319_ = lean_ctor_get(v___x_1280_, 0);
v_isSharedCheck_1326_ = !lean_is_exclusive(v___x_1280_);
if (v_isSharedCheck_1326_ == 0)
{
v___x_1321_ = v___x_1280_;
v_isShared_1322_ = v_isSharedCheck_1326_;
goto v_resetjp_1320_;
}
else
{
lean_inc(v_a_1319_);
lean_dec(v___x_1280_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1326_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
lean_object* v___x_1324_; 
if (v_isShared_1322_ == 0)
{
v___x_1324_ = v___x_1321_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v_a_1319_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
return v___x_1324_;
}
}
}
}
else
{
lean_object* v_a_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1334_; 
lean_dec(v_a_1258_);
lean_dec_ref(v_holes_1244_);
lean_dec_ref(v_expr_1243_);
lean_dec(v_a_1234_);
v_a_1327_ = lean_ctor_get(v___x_1278_, 0);
v_isSharedCheck_1334_ = !lean_is_exclusive(v___x_1278_);
if (v_isSharedCheck_1334_ == 0)
{
v___x_1329_ = v___x_1278_;
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_a_1327_);
lean_dec(v___x_1278_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1332_; 
if (v_isShared_1330_ == 0)
{
v___x_1332_ = v___x_1329_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v_a_1327_);
v___x_1332_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
return v___x_1332_;
}
}
}
v___jp_1260_:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; uint8_t v___x_1272_; 
lean_inc(v_mvarId_1259_);
v___x_1269_ = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(v_mvarId_1259_, v_expr_1243_, v___y_1266_);
lean_dec_ref(v___x_1269_);
v___x_1270_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1267_);
v___x_1271_ = l_Lean_Meta_Sym_sym_debug;
v___x_1272_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__3(v___x_1270_, v___x_1271_);
lean_dec_ref(v___x_1270_);
if (v___x_1272_ == 0)
{
v___y_1247_ = v___y_1262_;
v___y_1248_ = v___y_1265_;
v___y_1249_ = v___y_1266_;
v___y_1250_ = v___y_1267_;
v___y_1251_ = v___y_1268_;
goto v___jp_1246_;
}
else
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___f_1276_; lean_object* v___x_1277_; 
v___x_1273_ = lean_unsigned_to_nat(0u);
v___x_1274_ = lean_array_get_size(v_holes_1244_);
v___x_1275_ = lean_box(v___x_1272_);
lean_inc_ref(v_holes_1244_);
v___f_1276_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Grind_refineRawTerm___lam__2___boxed), 11, 4);
lean_closure_set(v___f_1276_, 0, v___x_1273_);
lean_closure_set(v___f_1276_, 1, v___x_1274_);
lean_closure_set(v___f_1276_, 2, v___x_1275_);
lean_closure_set(v___f_1276_, 3, v_holes_1244_);
v___x_1277_ = l_Lean_Elab_Tactic_Grind_liftSymM___redArg(v___f_1276_, v___y_1261_, v___y_1262_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_);
if (lean_ptr_tag(v___x_1277_) == 0)
{
lean_dec_ref_known(v___x_1277_, 1);
v___y_1247_ = v___y_1262_;
v___y_1248_ = v___y_1265_;
v___y_1249_ = v___y_1266_;
v___y_1250_ = v___y_1267_;
v___y_1251_ = v___y_1268_;
goto v___jp_1246_;
}
else
{
lean_dec_ref(v_holes_1244_);
lean_dec(v_a_1234_);
return v___x_1277_;
}
}
}
}
else
{
lean_object* v_a_1335_; lean_object* v___x_1337_; uint8_t v_isShared_1338_; uint8_t v_isSharedCheck_1342_; 
lean_dec_ref(v_holes_1244_);
lean_dec_ref(v_expr_1243_);
lean_dec(v_a_1234_);
v_a_1335_ = lean_ctor_get(v___x_1257_, 0);
v_isSharedCheck_1342_ = !lean_is_exclusive(v___x_1257_);
if (v_isSharedCheck_1342_ == 0)
{
v___x_1337_ = v___x_1257_;
v_isShared_1338_ = v_isSharedCheck_1342_;
goto v_resetjp_1336_;
}
else
{
lean_inc(v_a_1335_);
lean_dec(v___x_1257_);
v___x_1337_ = lean_box(0);
v_isShared_1338_ = v_isSharedCheck_1342_;
goto v_resetjp_1336_;
}
v_resetjp_1336_:
{
lean_object* v___x_1340_; 
if (v_isShared_1338_ == 0)
{
v___x_1340_ = v___x_1337_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_a_1335_);
v___x_1340_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
return v___x_1340_;
}
}
}
}
else
{
lean_dec_ref(v_holes_1244_);
lean_dec_ref(v_expr_1243_);
lean_dec(v_a_1234_);
return v___x_1256_;
}
v___jp_1246_:
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1252_ = lean_array_to_list(v_holes_1244_);
v___x_1253_ = lean_box(0);
v___x_1254_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__1(v_a_1234_, v___x_1252_, v___x_1253_);
lean_dec(v_a_1234_);
v___x_1255_ = l_Lean_Elab_Tactic_Grind_replaceMainGoal___redArg(v___x_1254_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_);
return v___x_1255_;
}
}
else
{
lean_object* v_a_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1350_; 
lean_dec(v_a_1234_);
v_a_1343_ = lean_ctor_get(v___x_1241_, 0);
v_isSharedCheck_1350_ = !lean_is_exclusive(v___x_1241_);
if (v_isSharedCheck_1350_ == 0)
{
v___x_1345_ = v___x_1241_;
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_a_1343_);
lean_dec(v___x_1241_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1348_; 
if (v_isShared_1346_ == 0)
{
v___x_1348_ = v___x_1345_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_a_1343_);
v___x_1348_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
return v___x_1348_;
}
}
}
}
else
{
lean_object* v_a_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1358_; 
lean_dec(v_a_1234_);
v_a_1351_ = lean_ctor_get(v___x_1235_, 0);
v_isSharedCheck_1358_ = !lean_is_exclusive(v___x_1235_);
if (v_isSharedCheck_1358_ == 0)
{
v___x_1353_ = v___x_1235_;
v_isShared_1354_ = v_isSharedCheck_1358_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_a_1351_);
lean_dec(v___x_1235_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1358_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1356_; 
if (v_isShared_1354_ == 0)
{
v___x_1356_ = v___x_1353_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1357_; 
v_reuseFailAlloc_1357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1357_, 0, v_a_1351_);
v___x_1356_ = v_reuseFailAlloc_1357_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
return v___x_1356_;
}
}
}
}
else
{
lean_object* v_a_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1366_; 
v_a_1359_ = lean_ctor_get(v___x_1233_, 0);
v_isSharedCheck_1366_ = !lean_is_exclusive(v___x_1233_);
if (v_isSharedCheck_1366_ == 0)
{
v___x_1361_ = v___x_1233_;
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
else
{
lean_inc(v_a_1359_);
lean_dec(v___x_1233_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1366_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
lean_object* v___x_1364_; 
if (v_isShared_1362_ == 0)
{
v___x_1364_ = v___x_1361_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_a_1359_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
return v___x_1364_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Grind_refineRawTerm___boxed(lean_object* v_e_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Lean_Elab_Tactic_Grind_refineRawTerm(v_e_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_, v_a_1373_, v_a_1374_, v_a_1375_);
lean_dec(v_a_1375_);
lean_dec_ref(v_a_1374_);
lean_dec(v_a_1373_);
lean_dec_ref(v_a_1372_);
lean_dec(v_a_1371_);
lean_dec_ref(v_a_1370_);
lean_dec(v_a_1369_);
lean_dec_ref(v_a_1368_);
lean_dec(v_e_1367_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2(lean_object* v_mvarId_1378_, lean_object* v_val_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
lean_object* v___x_1389_; 
v___x_1389_ = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___redArg(v_mvarId_1378_, v_val_1379_, v___y_1385_);
return v___x_1389_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2___boxed(lean_object* v_mvarId_1390_, lean_object* v_val_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2(v_mvarId_1390_, v_val_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_);
lean_dec(v___y_1399_);
lean_dec_ref(v___y_1398_);
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6(lean_object* v_00_u03b1_1402_, lean_object* v_msg_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v___x_1411_; 
v___x_1411_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___redArg(v_msg_1403_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
return v___x_1411_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6___boxed(lean_object* v_00_u03b1_1412_, lean_object* v_msg_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_res_1421_; 
v_res_1421_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__6(v_00_u03b1_1412_, v_msg_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
lean_dec(v___y_1415_);
lean_dec_ref(v___y_1414_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9(lean_object* v_00_u03b1_1422_, lean_object* v_msg_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___redArg(v_msg_1423_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9___boxed(lean_object* v_00_u03b1_1434_, lean_object* v_msg_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
lean_object* v_res_1445_; 
v_res_1445_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__9(v_00_u03b1_1434_, v_msg_1435_, v___y_1436_, v___y_1437_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
lean_dec(v___y_1443_);
lean_dec_ref(v___y_1442_);
lean_dec(v___y_1441_);
lean_dec_ref(v___y_1440_);
lean_dec(v___y_1439_);
lean_dec_ref(v___y_1438_);
lean_dec(v___y_1437_);
lean_dec_ref(v___y_1436_);
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2(lean_object* v_00_u03b2_1446_, lean_object* v_x_1447_, lean_object* v_x_1448_, lean_object* v_x_1449_){
_start:
{
lean_object* v___x_1450_; 
v___x_1450_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2___redArg(v_x_1447_, v_x_1448_, v_x_1449_);
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5(lean_object* v_00_u03b2_1451_, lean_object* v_x_1452_, size_t v_x_1453_, size_t v_x_1454_, lean_object* v_x_1455_, lean_object* v_x_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___redArg(v_x_1452_, v_x_1453_, v_x_1454_, v_x_1455_, v_x_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1458_, lean_object* v_x_1459_, lean_object* v_x_1460_, lean_object* v_x_1461_, lean_object* v_x_1462_, lean_object* v_x_1463_){
_start:
{
size_t v_x_21380__boxed_1464_; size_t v_x_21381__boxed_1465_; lean_object* v_res_1466_; 
v_x_21380__boxed_1464_ = lean_unbox_usize(v_x_1460_);
lean_dec(v_x_1460_);
v_x_21381__boxed_1465_ = lean_unbox_usize(v_x_1461_);
lean_dec(v_x_1461_);
v_res_1466_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5(v_00_u03b2_1458_, v_x_1459_, v_x_21380__boxed_1464_, v_x_21381__boxed_1465_, v_x_1462_, v_x_1463_);
return v_res_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12(lean_object* v_00_u03b2_1467_, lean_object* v_n_1468_, lean_object* v_k_1469_, lean_object* v_v_1470_){
_start:
{
lean_object* v___x_1471_; 
v___x_1471_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12___redArg(v_n_1468_, v_k_1469_, v_v_1470_);
return v___x_1471_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13(lean_object* v_00_u03b2_1472_, size_t v_depth_1473_, lean_object* v_keys_1474_, lean_object* v_vals_1475_, lean_object* v_heq_1476_, lean_object* v_i_1477_, lean_object* v_entries_1478_){
_start:
{
lean_object* v___x_1479_; 
v___x_1479_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___redArg(v_depth_1473_, v_keys_1474_, v_vals_1475_, v_i_1477_, v_entries_1478_);
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13___boxed(lean_object* v_00_u03b2_1480_, lean_object* v_depth_1481_, lean_object* v_keys_1482_, lean_object* v_vals_1483_, lean_object* v_heq_1484_, lean_object* v_i_1485_, lean_object* v_entries_1486_){
_start:
{
size_t v_depth_boxed_1487_; lean_object* v_res_1488_; 
v_depth_boxed_1487_ = lean_unbox_usize(v_depth_1481_);
lean_dec(v_depth_1481_);
v_res_1488_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__13(v_00_u03b2_1480_, v_depth_boxed_1487_, v_keys_1482_, v_vals_1483_, v_heq_1484_, v_i_1485_, v_entries_1486_);
lean_dec_ref(v_vals_1483_);
lean_dec_ref(v_keys_1482_);
return v_res_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17(lean_object* v_00_u03b2_1489_, lean_object* v_x_1490_, lean_object* v_x_1491_, lean_object* v_x_1492_, lean_object* v_x_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Elab_Tactic_Grind_refineRawTerm_spec__2_spec__2_spec__5_spec__12_spec__17___redArg(v_x_1490_, v_x_1491_, v_x_1492_, v_x_1493_);
return v___x_1494_;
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
