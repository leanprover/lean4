// Lean compiler output
// Module: Lean.Replay
// Imports: import Lean.CoreM public import Lean.AddDecl import Lean.Util.FoldConsts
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
lean_object* lean_elab_environment_to_kernel_env(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_getUsedConstantsAsSet(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_add_decl(lean_object*, size_t, size_t, lean_object*, lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Kernel_Exception_toMessageData(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
lean_object* l_Lean_ConstantInfo_name(lean_object*);
lean_object* lean_environment_find(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Declaration_getNames(lean_object*);
uint8_t l_Lean_instBEqConstantInfo_beq(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
uint8_t l_Lean_instBEqConstructorVal_beq(lean_object*, lean_object*);
uint8_t l_Lean_instBEqRecursorVal_beq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t l_Lean_ConstantInfo_isUnsafe(lean_object*);
uint8_t l_Lean_ConstantInfo_isPartial(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Std_DHashMap_Internal_AssocList_length___redArg(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_Environment_ofKernelEnv(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg___boxed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__5___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Invalid quotient constant "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Invalid inductive type "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__13(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__0 = (const lean_object*)&l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__0_value;
static const lean_string_object l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "', listed in the `all` field of '"};
static const lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__1 = (const lean_object*)&l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__1_value;
static const lean_string_object l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "', is not a stored inductive type"};
static const lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__2 = (const lean_object*)&l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "', listed as a constructor of '"};
static const lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___closed__0 = (const lean_object*)&l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___closed__0_value;
static const lean_string_object l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "', is not a stored constructor"};
static const lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___closed__1 = (const lean_object*)&l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__11(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "while replaying declaration '"};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__0 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__0_value;
static const lean_string_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "':\n"};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__1 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__1_value;
static lean_once_cell_t l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__2;
static const lean_string_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "' is not a quotient constant"};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__3 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__3_value;
static const lean_string_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__4 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__4_value;
static const lean_ctor_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__4_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__5 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__5_value;
static const lean_string_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "inductive type '"};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__6 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__6_value;
static const lean_string_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "' is not listed in its own `all` field"};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__7 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__10 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__10_value;
static const lean_string_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Replay.0.Lean.Kernel.Environment.Replay.replayConstant"};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__9 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__9_value;
static const lean_string_object l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Lean.Replay"};
static const lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__8 = (const lean_object*)&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__8_value;
static lean_once_cell_t l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "No such constructor "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Invalid constructor "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "No such recursor "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Invalid recursor "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Kernel_Environment_replay_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declaration '"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "' is stored under the name '"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Kernel_Environment_replay_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Kernel_Environment_replay_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filter_go___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1(lean_object*);
static const lean_string_object l_Lean_Kernel_Environment_replay___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l_Lean_Kernel_Environment_replay___closed__0 = (const lean_object*)&l_Lean_Kernel_Environment_replay___closed__0_value;
static const lean_ctor_object l_Lean_Kernel_Environment_replay___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Kernel_Environment_replay___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_object* l_Lean_Kernel_Environment_replay___closed__1 = (const lean_object*)&l_Lean_Kernel_Environment_replay___closed__1_value;
static const lean_string_object l_Lean_Kernel_Environment_replay___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l_Lean_Kernel_Environment_replay___closed__2 = (const lean_object*)&l_Lean_Kernel_Environment_replay___closed__2_value;
static const lean_ctor_object l_Lean_Kernel_Environment_replay___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Kernel_Environment_replay___closed__2_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_object* l_Lean_Kernel_Environment_replay___closed__3 = (const lean_object*)&l_Lean_Kernel_Environment_replay___closed__3_value;
static const lean_string_object l_Lean_Kernel_Environment_replay___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l_Lean_Kernel_Environment_replay___closed__4 = (const lean_object*)&l_Lean_Kernel_Environment_replay___closed__4_value;
static const lean_string_object l_Lean_Kernel_Environment_replay___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Kernel_Environment_replay___closed__5 = (const lean_object*)&l_Lean_Kernel_Environment_replay___closed__5_value;
static const lean_ctor_object l_Lean_Kernel_Environment_replay___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Kernel_Environment_replay___closed__4_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_ctor_object l_Lean_Kernel_Environment_replay___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Kernel_Environment_replay___closed__6_value_aux_0),((lean_object*)&l_Lean_Kernel_Environment_replay___closed__5_value),LEAN_SCALAR_PTR_LITERAL(113, 212, 171, 80, 86, 90, 103, 206)}};
static const lean_object* l_Lean_Kernel_Environment_replay___closed__6 = (const lean_object*)&l_Lean_Kernel_Environment_replay___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Kernel_Environment_replay(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Kernel_Environment_replay___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Environment_replay(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Environment_replay___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(lean_object* v_k_1_, lean_object* v_t_2_){
_start:
{
if (!lean_is_scalar(v_t_2_))
{
lean_object* v_k_3_; lean_object* v_v_4_; lean_object* v_l_5_; lean_object* v_r_6_; lean_object* v___x_8_; uint8_t v_isShared_9_; uint8_t v_isSharedCheck_633_; 
v_k_3_ = lean_ctor_get(v_t_2_, 1);
v_v_4_ = lean_ctor_get(v_t_2_, 2);
v_l_5_ = lean_ctor_get(v_t_2_, 3);
v_r_6_ = lean_ctor_get(v_t_2_, 4);
v_isSharedCheck_633_ = !lean_is_exclusive(v_t_2_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; 
v_unused_634_ = lean_ctor_get(v_t_2_, 0);
lean_dec(v_unused_634_);
v___x_8_ = v_t_2_;
v_isShared_9_ = v_isSharedCheck_633_;
goto v_resetjp_7_;
}
else
{
lean_inc(v_r_6_);
lean_inc(v_l_5_);
lean_inc(v_v_4_);
lean_inc(v_k_3_);
lean_dec(v_t_2_);
v___x_8_ = lean_box(0);
v_isShared_9_ = v_isSharedCheck_633_;
goto v_resetjp_7_;
}
v_resetjp_7_:
{
uint8_t v___x_10_; 
v___x_10_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1_, v_k_3_);
switch(v___x_10_)
{
case 0:
{
lean_object* v_impl_11_; lean_object* v___x_12_; 
v_impl_11_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_k_1_, v_l_5_);
v___x_12_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_11_))
{
if (!lean_is_scalar(v_r_6_))
{
lean_object* v_size_13_; lean_object* v_size_14_; lean_object* v_k_15_; lean_object* v_v_16_; lean_object* v_l_17_; lean_object* v_r_18_; lean_object* v___x_19_; lean_object* v___x_20_; uint8_t v___x_21_; 
v_size_13_ = lean_ctor_get(v_impl_11_, 0);
v_size_14_ = lean_ctor_get(v_r_6_, 0);
v_k_15_ = lean_ctor_get(v_r_6_, 1);
v_v_16_ = lean_ctor_get(v_r_6_, 2);
v_l_17_ = lean_ctor_get(v_r_6_, 3);
lean_inc(v_l_17_);
v_r_18_ = lean_ctor_get(v_r_6_, 4);
v___x_19_ = lean_unsigned_to_nat(3u);
v___x_20_ = lean_nat_mul(v___x_19_, v_size_13_);
v___x_21_ = lean_nat_dec_lt(v___x_20_, v_size_14_);
lean_dec(v___x_20_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_25_; 
lean_dec(v_l_17_);
v___x_22_ = lean_nat_add(v___x_12_, v_size_13_);
v___x_23_ = lean_nat_add(v___x_22_, v_size_14_);
lean_dec(v___x_22_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 3, v_impl_11_);
lean_ctor_set(v___x_8_, 0, v___x_23_);
v___x_25_ = v___x_8_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_26_; 
v_reuseFailAlloc_26_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_26_, 0, v___x_23_);
lean_ctor_set(v_reuseFailAlloc_26_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_26_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_26_, 3, v_impl_11_);
lean_ctor_set(v_reuseFailAlloc_26_, 4, v_r_6_);
v___x_25_ = v_reuseFailAlloc_26_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
return v___x_25_;
}
}
else
{
lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_81_; 
lean_inc(v_r_18_);
lean_inc(v_v_16_);
lean_inc(v_k_15_);
lean_inc(v_size_14_);
v_isSharedCheck_81_ = !lean_is_exclusive(v_r_6_);
if (v_isSharedCheck_81_ == 0)
{
lean_object* v_unused_82_; lean_object* v_unused_83_; lean_object* v_unused_84_; lean_object* v_unused_85_; lean_object* v_unused_86_; 
v_unused_82_ = lean_ctor_get(v_r_6_, 4);
lean_dec(v_unused_82_);
v_unused_83_ = lean_ctor_get(v_r_6_, 3);
lean_dec(v_unused_83_);
v_unused_84_ = lean_ctor_get(v_r_6_, 2);
lean_dec(v_unused_84_);
v_unused_85_ = lean_ctor_get(v_r_6_, 1);
lean_dec(v_unused_85_);
v_unused_86_ = lean_ctor_get(v_r_6_, 0);
lean_dec(v_unused_86_);
v___x_28_ = v_r_6_;
v_isShared_29_ = v_isSharedCheck_81_;
goto v_resetjp_27_;
}
else
{
lean_dec(v_r_6_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_81_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
lean_object* v_size_30_; lean_object* v_k_31_; lean_object* v_v_32_; lean_object* v_l_33_; lean_object* v_r_34_; lean_object* v_size_35_; lean_object* v___x_36_; lean_object* v___x_37_; uint8_t v___x_38_; 
v_size_30_ = lean_ctor_get(v_l_17_, 0);
v_k_31_ = lean_ctor_get(v_l_17_, 1);
v_v_32_ = lean_ctor_get(v_l_17_, 2);
v_l_33_ = lean_ctor_get(v_l_17_, 3);
v_r_34_ = lean_ctor_get(v_l_17_, 4);
v_size_35_ = lean_ctor_get(v_r_18_, 0);
v___x_36_ = lean_unsigned_to_nat(2u);
v___x_37_ = lean_nat_mul(v___x_36_, v_size_35_);
v___x_38_ = lean_nat_dec_lt(v_size_30_, v___x_37_);
lean_dec(v___x_37_);
if (v___x_38_ == 0)
{
lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_66_; 
lean_inc(v_r_34_);
lean_inc(v_l_33_);
lean_inc(v_v_32_);
lean_inc(v_k_31_);
v_isSharedCheck_66_ = !lean_is_exclusive(v_l_17_);
if (v_isSharedCheck_66_ == 0)
{
lean_object* v_unused_67_; lean_object* v_unused_68_; lean_object* v_unused_69_; lean_object* v_unused_70_; lean_object* v_unused_71_; 
v_unused_67_ = lean_ctor_get(v_l_17_, 4);
lean_dec(v_unused_67_);
v_unused_68_ = lean_ctor_get(v_l_17_, 3);
lean_dec(v_unused_68_);
v_unused_69_ = lean_ctor_get(v_l_17_, 2);
lean_dec(v_unused_69_);
v_unused_70_ = lean_ctor_get(v_l_17_, 1);
lean_dec(v_unused_70_);
v_unused_71_ = lean_ctor_get(v_l_17_, 0);
lean_dec(v_unused_71_);
v___x_40_ = v_l_17_;
v_isShared_41_ = v_isSharedCheck_66_;
goto v_resetjp_39_;
}
else
{
lean_dec(v_l_17_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_66_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___y_45_; lean_object* v___y_46_; lean_object* v___y_47_; lean_object* v___y_56_; 
v___x_42_ = lean_nat_add(v___x_12_, v_size_13_);
v___x_43_ = lean_nat_add(v___x_42_, v_size_14_);
lean_dec(v_size_14_);
if (!lean_is_scalar(v_l_33_))
{
lean_object* v_size_64_; 
v_size_64_ = lean_ctor_get(v_l_33_, 0);
lean_inc(v_size_64_);
v___y_56_ = v_size_64_;
goto v___jp_55_;
}
else
{
lean_object* v___x_65_; 
v___x_65_ = lean_unsigned_to_nat(0u);
v___y_56_ = v___x_65_;
goto v___jp_55_;
}
v___jp_44_:
{
lean_object* v___x_48_; lean_object* v___x_50_; 
v___x_48_ = lean_nat_add(v___y_46_, v___y_47_);
lean_dec(v___y_47_);
lean_dec(v___y_46_);
if (v_isShared_41_ == 0)
{
lean_ctor_set(v___x_40_, 4, v_r_18_);
lean_ctor_set(v___x_40_, 3, v_r_34_);
lean_ctor_set(v___x_40_, 2, v_v_16_);
lean_ctor_set(v___x_40_, 1, v_k_15_);
lean_ctor_set(v___x_40_, 0, v___x_48_);
v___x_50_ = v___x_40_;
goto v_reusejp_49_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_48_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v_k_15_);
lean_ctor_set(v_reuseFailAlloc_54_, 2, v_v_16_);
lean_ctor_set(v_reuseFailAlloc_54_, 3, v_r_34_);
lean_ctor_set(v_reuseFailAlloc_54_, 4, v_r_18_);
v___x_50_ = v_reuseFailAlloc_54_;
goto v_reusejp_49_;
}
v_reusejp_49_:
{
lean_object* v___x_52_; 
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 4, v___x_50_);
lean_ctor_set(v___x_28_, 3, v___y_45_);
lean_ctor_set(v___x_28_, 2, v_v_32_);
lean_ctor_set(v___x_28_, 1, v_k_31_);
lean_ctor_set(v___x_28_, 0, v___x_43_);
v___x_52_ = v___x_28_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v___x_43_);
lean_ctor_set(v_reuseFailAlloc_53_, 1, v_k_31_);
lean_ctor_set(v_reuseFailAlloc_53_, 2, v_v_32_);
lean_ctor_set(v_reuseFailAlloc_53_, 3, v___y_45_);
lean_ctor_set(v_reuseFailAlloc_53_, 4, v___x_50_);
v___x_52_ = v_reuseFailAlloc_53_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
return v___x_52_;
}
}
}
v___jp_55_:
{
lean_object* v___x_57_; lean_object* v___x_59_; 
v___x_57_ = lean_nat_add(v___x_42_, v___y_56_);
lean_dec(v___y_56_);
lean_dec(v___x_42_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v_l_33_);
lean_ctor_set(v___x_8_, 3, v_impl_11_);
lean_ctor_set(v___x_8_, 0, v___x_57_);
v___x_59_ = v___x_8_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v___x_57_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_63_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_63_, 3, v_impl_11_);
lean_ctor_set(v_reuseFailAlloc_63_, 4, v_l_33_);
v___x_59_ = v_reuseFailAlloc_63_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
lean_object* v___x_60_; 
v___x_60_ = lean_nat_add(v___x_12_, v_size_35_);
if (!lean_is_scalar(v_r_34_))
{
lean_object* v_size_61_; 
v_size_61_ = lean_ctor_get(v_r_34_, 0);
lean_inc(v_size_61_);
v___y_45_ = v___x_59_;
v___y_46_ = v___x_60_;
v___y_47_ = v_size_61_;
goto v___jp_44_;
}
else
{
lean_object* v___x_62_; 
v___x_62_ = lean_unsigned_to_nat(0u);
v___y_45_ = v___x_59_;
v___y_46_ = v___x_60_;
v___y_47_ = v___x_62_;
goto v___jp_44_;
}
}
}
}
}
else
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_76_; 
v___x_72_ = lean_nat_add(v___x_12_, v_size_13_);
v___x_73_ = lean_nat_add(v___x_72_, v_size_14_);
lean_dec(v_size_14_);
v___x_74_ = lean_nat_add(v___x_72_, v_size_30_);
lean_dec(v___x_72_);
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 4, v_l_17_);
lean_ctor_set(v___x_28_, 3, v_impl_11_);
lean_ctor_set(v___x_28_, 2, v_v_4_);
lean_ctor_set(v___x_28_, 1, v_k_3_);
lean_ctor_set(v___x_28_, 0, v___x_74_);
v___x_76_ = v___x_28_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v___x_74_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_80_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_80_, 3, v_impl_11_);
lean_ctor_set(v_reuseFailAlloc_80_, 4, v_l_17_);
v___x_76_ = v_reuseFailAlloc_80_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
lean_object* v___x_78_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v_r_18_);
lean_ctor_set(v___x_8_, 3, v___x_76_);
lean_ctor_set(v___x_8_, 2, v_v_16_);
lean_ctor_set(v___x_8_, 1, v_k_15_);
lean_ctor_set(v___x_8_, 0, v___x_73_);
v___x_78_ = v___x_8_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v___x_73_);
lean_ctor_set(v_reuseFailAlloc_79_, 1, v_k_15_);
lean_ctor_set(v_reuseFailAlloc_79_, 2, v_v_16_);
lean_ctor_set(v_reuseFailAlloc_79_, 3, v___x_76_);
lean_ctor_set(v_reuseFailAlloc_79_, 4, v_r_18_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
return v___x_78_;
}
}
}
}
}
}
else
{
lean_object* v_size_87_; lean_object* v___x_88_; lean_object* v___x_90_; 
v_size_87_ = lean_ctor_get(v_impl_11_, 0);
v___x_88_ = lean_nat_add(v___x_12_, v_size_87_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 3, v_impl_11_);
lean_ctor_set(v___x_8_, 0, v___x_88_);
v___x_90_ = v___x_8_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v___x_88_);
lean_ctor_set(v_reuseFailAlloc_91_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_91_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_91_, 3, v_impl_11_);
lean_ctor_set(v_reuseFailAlloc_91_, 4, v_r_6_);
v___x_90_ = v_reuseFailAlloc_91_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
return v___x_90_;
}
}
}
else
{
if (!lean_is_scalar(v_r_6_))
{
lean_object* v_l_92_; 
v_l_92_ = lean_ctor_get(v_r_6_, 3);
lean_inc(v_l_92_);
if (!lean_is_scalar(v_l_92_))
{
lean_object* v_r_93_; 
v_r_93_ = lean_ctor_get(v_r_6_, 4);
lean_inc(v_r_93_);
if (!lean_is_scalar(v_r_93_))
{
lean_object* v_size_94_; lean_object* v_k_95_; lean_object* v_v_96_; lean_object* v___x_98_; uint8_t v_isShared_99_; uint8_t v_isSharedCheck_109_; 
v_size_94_ = lean_ctor_get(v_r_6_, 0);
v_k_95_ = lean_ctor_get(v_r_6_, 1);
v_v_96_ = lean_ctor_get(v_r_6_, 2);
v_isSharedCheck_109_ = !lean_is_exclusive(v_r_6_);
if (v_isSharedCheck_109_ == 0)
{
lean_object* v_unused_110_; lean_object* v_unused_111_; 
v_unused_110_ = lean_ctor_get(v_r_6_, 4);
lean_dec(v_unused_110_);
v_unused_111_ = lean_ctor_get(v_r_6_, 3);
lean_dec(v_unused_111_);
v___x_98_ = v_r_6_;
v_isShared_99_ = v_isSharedCheck_109_;
goto v_resetjp_97_;
}
else
{
lean_inc(v_v_96_);
lean_inc(v_k_95_);
lean_inc(v_size_94_);
lean_dec(v_r_6_);
v___x_98_ = lean_box(0);
v_isShared_99_ = v_isSharedCheck_109_;
goto v_resetjp_97_;
}
v_resetjp_97_:
{
lean_object* v_size_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_104_; 
v_size_100_ = lean_ctor_get(v_l_92_, 0);
v___x_101_ = lean_nat_add(v___x_12_, v_size_94_);
lean_dec(v_size_94_);
v___x_102_ = lean_nat_add(v___x_12_, v_size_100_);
if (v_isShared_99_ == 0)
{
lean_ctor_set(v___x_98_, 4, v_l_92_);
lean_ctor_set(v___x_98_, 3, v_impl_11_);
lean_ctor_set(v___x_98_, 2, v_v_4_);
lean_ctor_set(v___x_98_, 1, v_k_3_);
lean_ctor_set(v___x_98_, 0, v___x_102_);
v___x_104_ = v___x_98_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v___x_102_);
lean_ctor_set(v_reuseFailAlloc_108_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_108_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_108_, 3, v_impl_11_);
lean_ctor_set(v_reuseFailAlloc_108_, 4, v_l_92_);
v___x_104_ = v_reuseFailAlloc_108_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___x_106_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v_r_93_);
lean_ctor_set(v___x_8_, 3, v___x_104_);
lean_ctor_set(v___x_8_, 2, v_v_96_);
lean_ctor_set(v___x_8_, 1, v_k_95_);
lean_ctor_set(v___x_8_, 0, v___x_101_);
v___x_106_ = v___x_8_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v___x_101_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_107_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_107_, 3, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_107_, 4, v_r_93_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
}
}
else
{
lean_object* v_k_112_; lean_object* v_v_113_; lean_object* v___x_115_; uint8_t v_isShared_116_; uint8_t v_isSharedCheck_136_; 
v_k_112_ = lean_ctor_get(v_r_6_, 1);
v_v_113_ = lean_ctor_get(v_r_6_, 2);
v_isSharedCheck_136_ = !lean_is_exclusive(v_r_6_);
if (v_isSharedCheck_136_ == 0)
{
lean_object* v_unused_137_; lean_object* v_unused_138_; lean_object* v_unused_139_; 
v_unused_137_ = lean_ctor_get(v_r_6_, 4);
lean_dec(v_unused_137_);
v_unused_138_ = lean_ctor_get(v_r_6_, 3);
lean_dec(v_unused_138_);
v_unused_139_ = lean_ctor_get(v_r_6_, 0);
lean_dec(v_unused_139_);
v___x_115_ = v_r_6_;
v_isShared_116_ = v_isSharedCheck_136_;
goto v_resetjp_114_;
}
else
{
lean_inc(v_v_113_);
lean_inc(v_k_112_);
lean_dec(v_r_6_);
v___x_115_ = lean_box(0);
v_isShared_116_ = v_isSharedCheck_136_;
goto v_resetjp_114_;
}
v_resetjp_114_:
{
lean_object* v_k_117_; lean_object* v_v_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_132_; 
v_k_117_ = lean_ctor_get(v_l_92_, 1);
v_v_118_ = lean_ctor_get(v_l_92_, 2);
v_isSharedCheck_132_ = !lean_is_exclusive(v_l_92_);
if (v_isSharedCheck_132_ == 0)
{
lean_object* v_unused_133_; lean_object* v_unused_134_; lean_object* v_unused_135_; 
v_unused_133_ = lean_ctor_get(v_l_92_, 4);
lean_dec(v_unused_133_);
v_unused_134_ = lean_ctor_get(v_l_92_, 3);
lean_dec(v_unused_134_);
v_unused_135_ = lean_ctor_get(v_l_92_, 0);
lean_dec(v_unused_135_);
v___x_120_ = v_l_92_;
v_isShared_121_ = v_isSharedCheck_132_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_v_118_);
lean_inc(v_k_117_);
lean_dec(v_l_92_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_132_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v___x_122_; lean_object* v___x_124_; 
v___x_122_ = lean_unsigned_to_nat(3u);
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 4, v_r_93_);
lean_ctor_set(v___x_120_, 3, v_r_93_);
lean_ctor_set(v___x_120_, 2, v_v_4_);
lean_ctor_set(v___x_120_, 1, v_k_3_);
lean_ctor_set(v___x_120_, 0, v___x_12_);
v___x_124_ = v___x_120_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_12_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_131_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_131_, 3, v_r_93_);
lean_ctor_set(v_reuseFailAlloc_131_, 4, v_r_93_);
v___x_124_ = v_reuseFailAlloc_131_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
lean_object* v___x_126_; 
if (v_isShared_116_ == 0)
{
lean_ctor_set(v___x_115_, 3, v_r_93_);
lean_ctor_set(v___x_115_, 0, v___x_12_);
v___x_126_ = v___x_115_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v___x_12_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v_k_112_);
lean_ctor_set(v_reuseFailAlloc_130_, 2, v_v_113_);
lean_ctor_set(v_reuseFailAlloc_130_, 3, v_r_93_);
lean_ctor_set(v_reuseFailAlloc_130_, 4, v_r_93_);
v___x_126_ = v_reuseFailAlloc_130_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
lean_object* v___x_128_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v___x_126_);
lean_ctor_set(v___x_8_, 3, v___x_124_);
lean_ctor_set(v___x_8_, 2, v_v_118_);
lean_ctor_set(v___x_8_, 1, v_k_117_);
lean_ctor_set(v___x_8_, 0, v___x_122_);
v___x_128_ = v___x_8_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v___x_122_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_k_117_);
lean_ctor_set(v_reuseFailAlloc_129_, 2, v_v_118_);
lean_ctor_set(v_reuseFailAlloc_129_, 3, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_129_, 4, v___x_126_);
v___x_128_ = v_reuseFailAlloc_129_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
return v___x_128_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_140_; 
v_r_140_ = lean_ctor_get(v_r_6_, 4);
lean_inc(v_r_140_);
if (!lean_is_scalar(v_r_140_))
{
lean_object* v_k_141_; lean_object* v_v_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_153_; 
v_k_141_ = lean_ctor_get(v_r_6_, 1);
v_v_142_ = lean_ctor_get(v_r_6_, 2);
v_isSharedCheck_153_ = !lean_is_exclusive(v_r_6_);
if (v_isSharedCheck_153_ == 0)
{
lean_object* v_unused_154_; lean_object* v_unused_155_; lean_object* v_unused_156_; 
v_unused_154_ = lean_ctor_get(v_r_6_, 4);
lean_dec(v_unused_154_);
v_unused_155_ = lean_ctor_get(v_r_6_, 3);
lean_dec(v_unused_155_);
v_unused_156_ = lean_ctor_get(v_r_6_, 0);
lean_dec(v_unused_156_);
v___x_144_ = v_r_6_;
v_isShared_145_ = v_isSharedCheck_153_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_v_142_);
lean_inc(v_k_141_);
lean_dec(v_r_6_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_153_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
lean_object* v___x_146_; lean_object* v___x_148_; 
v___x_146_ = lean_unsigned_to_nat(3u);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v_l_92_);
lean_ctor_set(v___x_144_, 2, v_v_4_);
lean_ctor_set(v___x_144_, 1, v_k_3_);
lean_ctor_set(v___x_144_, 0, v___x_12_);
v___x_148_ = v___x_144_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v___x_12_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_152_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_152_, 3, v_l_92_);
lean_ctor_set(v_reuseFailAlloc_152_, 4, v_l_92_);
v___x_148_ = v_reuseFailAlloc_152_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
lean_object* v___x_150_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v_r_140_);
lean_ctor_set(v___x_8_, 3, v___x_148_);
lean_ctor_set(v___x_8_, 2, v_v_142_);
lean_ctor_set(v___x_8_, 1, v_k_141_);
lean_ctor_set(v___x_8_, 0, v___x_146_);
v___x_150_ = v___x_8_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_146_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v_k_141_);
lean_ctor_set(v_reuseFailAlloc_151_, 2, v_v_142_);
lean_ctor_set(v_reuseFailAlloc_151_, 3, v___x_148_);
lean_ctor_set(v_reuseFailAlloc_151_, 4, v_r_140_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
}
}
else
{
lean_object* v_size_157_; lean_object* v_k_158_; lean_object* v_v_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_170_; 
v_size_157_ = lean_ctor_get(v_r_6_, 0);
v_k_158_ = lean_ctor_get(v_r_6_, 1);
v_v_159_ = lean_ctor_get(v_r_6_, 2);
v_isSharedCheck_170_ = !lean_is_exclusive(v_r_6_);
if (v_isSharedCheck_170_ == 0)
{
lean_object* v_unused_171_; lean_object* v_unused_172_; 
v_unused_171_ = lean_ctor_get(v_r_6_, 4);
lean_dec(v_unused_171_);
v_unused_172_ = lean_ctor_get(v_r_6_, 3);
lean_dec(v_unused_172_);
v___x_161_ = v_r_6_;
v_isShared_162_ = v_isSharedCheck_170_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_v_159_);
lean_inc(v_k_158_);
lean_inc(v_size_157_);
lean_dec(v_r_6_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_170_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_164_; 
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 3, v_r_140_);
v___x_164_ = v___x_161_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_size_157_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_k_158_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v_v_159_);
lean_ctor_set(v_reuseFailAlloc_169_, 3, v_r_140_);
lean_ctor_set(v_reuseFailAlloc_169_, 4, v_r_140_);
v___x_164_ = v_reuseFailAlloc_169_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
lean_object* v___x_165_; lean_object* v___x_167_; 
v___x_165_ = lean_unsigned_to_nat(2u);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v___x_164_);
lean_ctor_set(v___x_8_, 3, v_r_140_);
lean_ctor_set(v___x_8_, 0, v___x_165_);
v___x_167_ = v___x_8_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v___x_165_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_168_, 3, v_r_140_);
lean_ctor_set(v_reuseFailAlloc_168_, 4, v___x_164_);
v___x_167_ = v_reuseFailAlloc_168_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
return v___x_167_;
}
}
}
}
}
}
else
{
lean_object* v___x_174_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 3, v_r_6_);
lean_ctor_set(v___x_8_, 0, v___x_12_);
v___x_174_ = v___x_8_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_12_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_175_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_175_, 3, v_r_6_);
lean_ctor_set(v_reuseFailAlloc_175_, 4, v_r_6_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
}
}
case 1:
{
lean_del_object(v___x_8_);
lean_dec(v_v_4_);
lean_dec(v_k_3_);
if (!lean_is_scalar(v_l_5_))
{
if (!lean_is_scalar(v_r_6_))
{
lean_object* v_size_176_; lean_object* v_k_177_; lean_object* v_v_178_; lean_object* v_l_179_; lean_object* v_r_180_; lean_object* v_size_181_; lean_object* v_k_182_; lean_object* v_v_183_; lean_object* v_l_184_; lean_object* v_r_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v_size_176_ = lean_ctor_get(v_l_5_, 0);
v_k_177_ = lean_ctor_get(v_l_5_, 1);
v_v_178_ = lean_ctor_get(v_l_5_, 2);
v_l_179_ = lean_ctor_get(v_l_5_, 3);
v_r_180_ = lean_ctor_get(v_l_5_, 4);
lean_inc(v_r_180_);
v_size_181_ = lean_ctor_get(v_r_6_, 0);
v_k_182_ = lean_ctor_get(v_r_6_, 1);
v_v_183_ = lean_ctor_get(v_r_6_, 2);
v_l_184_ = lean_ctor_get(v_r_6_, 3);
lean_inc(v_l_184_);
v_r_185_ = lean_ctor_get(v_r_6_, 4);
v___x_186_ = lean_unsigned_to_nat(1u);
v___x_187_ = lean_nat_dec_lt(v_size_176_, v_size_181_);
if (v___x_187_ == 0)
{
lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_323_; 
lean_inc(v_l_179_);
lean_inc(v_v_178_);
lean_inc(v_k_177_);
v_isSharedCheck_323_ = !lean_is_exclusive(v_l_5_);
if (v_isSharedCheck_323_ == 0)
{
lean_object* v_unused_324_; lean_object* v_unused_325_; lean_object* v_unused_326_; lean_object* v_unused_327_; lean_object* v_unused_328_; 
v_unused_324_ = lean_ctor_get(v_l_5_, 4);
lean_dec(v_unused_324_);
v_unused_325_ = lean_ctor_get(v_l_5_, 3);
lean_dec(v_unused_325_);
v_unused_326_ = lean_ctor_get(v_l_5_, 2);
lean_dec(v_unused_326_);
v_unused_327_ = lean_ctor_get(v_l_5_, 1);
lean_dec(v_unused_327_);
v_unused_328_ = lean_ctor_get(v_l_5_, 0);
lean_dec(v_unused_328_);
v___x_189_ = v_l_5_;
v_isShared_190_ = v_isSharedCheck_323_;
goto v_resetjp_188_;
}
else
{
lean_dec(v_l_5_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_323_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_191_; lean_object* v_tree_192_; 
v___x_191_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_177_, v_v_178_, v_l_179_, v_r_180_);
v_tree_192_ = lean_ctor_get(v___x_191_, 2);
if (!lean_is_scalar(v_tree_192_))
{
lean_object* v_k_193_; lean_object* v_v_194_; lean_object* v_size_195_; lean_object* v___x_196_; lean_object* v___x_197_; uint8_t v___x_198_; 
lean_inc_ref(v_tree_192_);
v_k_193_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_k_193_);
v_v_194_ = lean_ctor_get(v___x_191_, 1);
lean_inc(v_v_194_);
lean_dec_ref(v___x_191_);
v_size_195_ = lean_ctor_get(v_tree_192_, 0);
v___x_196_ = lean_unsigned_to_nat(3u);
v___x_197_ = lean_nat_mul(v___x_196_, v_size_195_);
v___x_198_ = lean_nat_dec_lt(v___x_197_, v_size_181_);
lean_dec(v___x_197_);
if (v___x_198_ == 0)
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_202_; 
lean_dec(v_l_184_);
v___x_199_ = lean_nat_add(v___x_186_, v_size_195_);
v___x_200_ = lean_nat_add(v___x_199_, v_size_181_);
lean_dec(v___x_199_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 4, v_r_6_);
lean_ctor_set(v___x_189_, 3, v_tree_192_);
lean_ctor_set(v___x_189_, 2, v_v_194_);
lean_ctor_set(v___x_189_, 1, v_k_193_);
lean_ctor_set(v___x_189_, 0, v___x_200_);
v___x_202_ = v___x_189_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_200_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v_k_193_);
lean_ctor_set(v_reuseFailAlloc_203_, 2, v_v_194_);
lean_ctor_set(v_reuseFailAlloc_203_, 3, v_tree_192_);
lean_ctor_set(v_reuseFailAlloc_203_, 4, v_r_6_);
v___x_202_ = v_reuseFailAlloc_203_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
return v___x_202_;
}
}
else
{
lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_258_; 
lean_inc(v_r_185_);
lean_inc(v_v_183_);
lean_inc(v_k_182_);
lean_inc(v_size_181_);
v_isSharedCheck_258_ = !lean_is_exclusive(v_r_6_);
if (v_isSharedCheck_258_ == 0)
{
lean_object* v_unused_259_; lean_object* v_unused_260_; lean_object* v_unused_261_; lean_object* v_unused_262_; lean_object* v_unused_263_; 
v_unused_259_ = lean_ctor_get(v_r_6_, 4);
lean_dec(v_unused_259_);
v_unused_260_ = lean_ctor_get(v_r_6_, 3);
lean_dec(v_unused_260_);
v_unused_261_ = lean_ctor_get(v_r_6_, 2);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_r_6_, 1);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_r_6_, 0);
lean_dec(v_unused_263_);
v___x_205_ = v_r_6_;
v_isShared_206_ = v_isSharedCheck_258_;
goto v_resetjp_204_;
}
else
{
lean_dec(v_r_6_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_258_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v_size_207_; lean_object* v_k_208_; lean_object* v_v_209_; lean_object* v_l_210_; lean_object* v_r_211_; lean_object* v_size_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v___x_215_; 
v_size_207_ = lean_ctor_get(v_l_184_, 0);
v_k_208_ = lean_ctor_get(v_l_184_, 1);
v_v_209_ = lean_ctor_get(v_l_184_, 2);
v_l_210_ = lean_ctor_get(v_l_184_, 3);
v_r_211_ = lean_ctor_get(v_l_184_, 4);
v_size_212_ = lean_ctor_get(v_r_185_, 0);
v___x_213_ = lean_unsigned_to_nat(2u);
v___x_214_ = lean_nat_mul(v___x_213_, v_size_212_);
v___x_215_ = lean_nat_dec_lt(v_size_207_, v___x_214_);
lean_dec(v___x_214_);
if (v___x_215_ == 0)
{
lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_243_; 
lean_inc(v_r_211_);
lean_inc(v_l_210_);
lean_inc(v_v_209_);
lean_inc(v_k_208_);
v_isSharedCheck_243_ = !lean_is_exclusive(v_l_184_);
if (v_isSharedCheck_243_ == 0)
{
lean_object* v_unused_244_; lean_object* v_unused_245_; lean_object* v_unused_246_; lean_object* v_unused_247_; lean_object* v_unused_248_; 
v_unused_244_ = lean_ctor_get(v_l_184_, 4);
lean_dec(v_unused_244_);
v_unused_245_ = lean_ctor_get(v_l_184_, 3);
lean_dec(v_unused_245_);
v_unused_246_ = lean_ctor_get(v_l_184_, 2);
lean_dec(v_unused_246_);
v_unused_247_ = lean_ctor_get(v_l_184_, 1);
lean_dec(v_unused_247_);
v_unused_248_ = lean_ctor_get(v_l_184_, 0);
lean_dec(v_unused_248_);
v___x_217_ = v_l_184_;
v_isShared_218_ = v_isSharedCheck_243_;
goto v_resetjp_216_;
}
else
{
lean_dec(v_l_184_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_243_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___y_222_; lean_object* v___y_223_; lean_object* v___y_224_; lean_object* v___y_233_; 
v___x_219_ = lean_nat_add(v___x_186_, v_size_195_);
v___x_220_ = lean_nat_add(v___x_219_, v_size_181_);
lean_dec(v_size_181_);
if (!lean_is_scalar(v_l_210_))
{
lean_object* v_size_241_; 
v_size_241_ = lean_ctor_get(v_l_210_, 0);
lean_inc(v_size_241_);
v___y_233_ = v_size_241_;
goto v___jp_232_;
}
else
{
lean_object* v___x_242_; 
v___x_242_ = lean_unsigned_to_nat(0u);
v___y_233_ = v___x_242_;
goto v___jp_232_;
}
v___jp_221_:
{
lean_object* v___x_225_; lean_object* v___x_227_; 
v___x_225_ = lean_nat_add(v___y_223_, v___y_224_);
lean_dec(v___y_224_);
lean_dec(v___y_223_);
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 4, v_r_185_);
lean_ctor_set(v___x_217_, 3, v_r_211_);
lean_ctor_set(v___x_217_, 2, v_v_183_);
lean_ctor_set(v___x_217_, 1, v_k_182_);
lean_ctor_set(v___x_217_, 0, v___x_225_);
v___x_227_ = v___x_217_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_231_, 1, v_k_182_);
lean_ctor_set(v_reuseFailAlloc_231_, 2, v_v_183_);
lean_ctor_set(v_reuseFailAlloc_231_, 3, v_r_211_);
lean_ctor_set(v_reuseFailAlloc_231_, 4, v_r_185_);
v___x_227_ = v_reuseFailAlloc_231_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_229_; 
if (v_isShared_206_ == 0)
{
lean_ctor_set(v___x_205_, 4, v___x_227_);
lean_ctor_set(v___x_205_, 3, v___y_222_);
lean_ctor_set(v___x_205_, 2, v_v_209_);
lean_ctor_set(v___x_205_, 1, v_k_208_);
lean_ctor_set(v___x_205_, 0, v___x_220_);
v___x_229_ = v___x_205_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_230_, 1, v_k_208_);
lean_ctor_set(v_reuseFailAlloc_230_, 2, v_v_209_);
lean_ctor_set(v_reuseFailAlloc_230_, 3, v___y_222_);
lean_ctor_set(v_reuseFailAlloc_230_, 4, v___x_227_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
return v___x_229_;
}
}
}
v___jp_232_:
{
lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_234_ = lean_nat_add(v___x_219_, v___y_233_);
lean_dec(v___y_233_);
lean_dec(v___x_219_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 4, v_l_210_);
lean_ctor_set(v___x_189_, 3, v_tree_192_);
lean_ctor_set(v___x_189_, 2, v_v_194_);
lean_ctor_set(v___x_189_, 1, v_k_193_);
lean_ctor_set(v___x_189_, 0, v___x_234_);
v___x_236_ = v___x_189_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_k_193_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v_v_194_);
lean_ctor_set(v_reuseFailAlloc_240_, 3, v_tree_192_);
lean_ctor_set(v_reuseFailAlloc_240_, 4, v_l_210_);
v___x_236_ = v_reuseFailAlloc_240_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_237_; 
v___x_237_ = lean_nat_add(v___x_186_, v_size_212_);
if (!lean_is_scalar(v_r_211_))
{
lean_object* v_size_238_; 
v_size_238_ = lean_ctor_get(v_r_211_, 0);
lean_inc(v_size_238_);
v___y_222_ = v___x_236_;
v___y_223_ = v___x_237_;
v___y_224_ = v_size_238_;
goto v___jp_221_;
}
else
{
lean_object* v___x_239_; 
v___x_239_ = lean_unsigned_to_nat(0u);
v___y_222_ = v___x_236_;
v___y_223_ = v___x_237_;
v___y_224_ = v___x_239_;
goto v___jp_221_;
}
}
}
}
}
else
{
lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_249_ = lean_nat_add(v___x_186_, v_size_195_);
v___x_250_ = lean_nat_add(v___x_249_, v_size_181_);
lean_dec(v_size_181_);
v___x_251_ = lean_nat_add(v___x_249_, v_size_207_);
lean_dec(v___x_249_);
if (v_isShared_206_ == 0)
{
lean_ctor_set(v___x_205_, 4, v_l_184_);
lean_ctor_set(v___x_205_, 3, v_tree_192_);
lean_ctor_set(v___x_205_, 2, v_v_194_);
lean_ctor_set(v___x_205_, 1, v_k_193_);
lean_ctor_set(v___x_205_, 0, v___x_251_);
v___x_253_ = v___x_205_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v_k_193_);
lean_ctor_set(v_reuseFailAlloc_257_, 2, v_v_194_);
lean_ctor_set(v_reuseFailAlloc_257_, 3, v_tree_192_);
lean_ctor_set(v_reuseFailAlloc_257_, 4, v_l_184_);
v___x_253_ = v_reuseFailAlloc_257_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
lean_object* v___x_255_; 
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 4, v_r_185_);
lean_ctor_set(v___x_189_, 3, v___x_253_);
lean_ctor_set(v___x_189_, 2, v_v_183_);
lean_ctor_set(v___x_189_, 1, v_k_182_);
lean_ctor_set(v___x_189_, 0, v___x_250_);
v___x_255_ = v___x_189_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v___x_250_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_k_182_);
lean_ctor_set(v_reuseFailAlloc_256_, 2, v_v_183_);
lean_ctor_set(v_reuseFailAlloc_256_, 3, v___x_253_);
lean_ctor_set(v_reuseFailAlloc_256_, 4, v_r_185_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
}
}
}
}
else
{
lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_317_; 
lean_inc(v_r_185_);
lean_inc(v_v_183_);
lean_inc(v_k_182_);
lean_inc(v_size_181_);
v_isSharedCheck_317_ = !lean_is_exclusive(v_r_6_);
if (v_isSharedCheck_317_ == 0)
{
lean_object* v_unused_318_; lean_object* v_unused_319_; lean_object* v_unused_320_; lean_object* v_unused_321_; lean_object* v_unused_322_; 
v_unused_318_ = lean_ctor_get(v_r_6_, 4);
lean_dec(v_unused_318_);
v_unused_319_ = lean_ctor_get(v_r_6_, 3);
lean_dec(v_unused_319_);
v_unused_320_ = lean_ctor_get(v_r_6_, 2);
lean_dec(v_unused_320_);
v_unused_321_ = lean_ctor_get(v_r_6_, 1);
lean_dec(v_unused_321_);
v_unused_322_ = lean_ctor_get(v_r_6_, 0);
lean_dec(v_unused_322_);
v___x_265_ = v_r_6_;
v_isShared_266_ = v_isSharedCheck_317_;
goto v_resetjp_264_;
}
else
{
lean_dec(v_r_6_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_317_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
if (!lean_is_scalar(v_l_184_))
{
if (!lean_is_scalar(v_r_185_))
{
lean_object* v_k_267_; lean_object* v_v_268_; lean_object* v_size_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_273_; 
lean_inc(v_tree_192_);
v_k_267_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_k_267_);
v_v_268_ = lean_ctor_get(v___x_191_, 1);
lean_inc(v_v_268_);
lean_dec_ref(v___x_191_);
v_size_269_ = lean_ctor_get(v_l_184_, 0);
v___x_270_ = lean_nat_add(v___x_186_, v_size_181_);
lean_dec(v_size_181_);
v___x_271_ = lean_nat_add(v___x_186_, v_size_269_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 4, v_l_184_);
lean_ctor_set(v___x_265_, 3, v_tree_192_);
lean_ctor_set(v___x_265_, 2, v_v_268_);
lean_ctor_set(v___x_265_, 1, v_k_267_);
lean_ctor_set(v___x_265_, 0, v___x_271_);
v___x_273_ = v___x_265_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_271_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v_k_267_);
lean_ctor_set(v_reuseFailAlloc_277_, 2, v_v_268_);
lean_ctor_set(v_reuseFailAlloc_277_, 3, v_tree_192_);
lean_ctor_set(v_reuseFailAlloc_277_, 4, v_l_184_);
v___x_273_ = v_reuseFailAlloc_277_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
lean_object* v___x_275_; 
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 4, v_r_185_);
lean_ctor_set(v___x_189_, 3, v___x_273_);
lean_ctor_set(v___x_189_, 2, v_v_183_);
lean_ctor_set(v___x_189_, 1, v_k_182_);
lean_ctor_set(v___x_189_, 0, v___x_270_);
v___x_275_ = v___x_189_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v___x_270_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v_k_182_);
lean_ctor_set(v_reuseFailAlloc_276_, 2, v_v_183_);
lean_ctor_set(v_reuseFailAlloc_276_, 3, v___x_273_);
lean_ctor_set(v_reuseFailAlloc_276_, 4, v_r_185_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
else
{
lean_object* v_k_278_; lean_object* v_v_279_; lean_object* v_k_280_; lean_object* v_v_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_295_; 
lean_dec(v_size_181_);
v_k_278_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_k_278_);
v_v_279_ = lean_ctor_get(v___x_191_, 1);
lean_inc(v_v_279_);
lean_dec_ref(v___x_191_);
v_k_280_ = lean_ctor_get(v_l_184_, 1);
v_v_281_ = lean_ctor_get(v_l_184_, 2);
v_isSharedCheck_295_ = !lean_is_exclusive(v_l_184_);
if (v_isSharedCheck_295_ == 0)
{
lean_object* v_unused_296_; lean_object* v_unused_297_; lean_object* v_unused_298_; 
v_unused_296_ = lean_ctor_get(v_l_184_, 4);
lean_dec(v_unused_296_);
v_unused_297_ = lean_ctor_get(v_l_184_, 3);
lean_dec(v_unused_297_);
v_unused_298_ = lean_ctor_get(v_l_184_, 0);
lean_dec(v_unused_298_);
v___x_283_ = v_l_184_;
v_isShared_284_ = v_isSharedCheck_295_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_v_281_);
lean_inc(v_k_280_);
lean_dec(v_l_184_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_295_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v___x_285_; lean_object* v___x_287_; 
v___x_285_ = lean_unsigned_to_nat(3u);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 4, v_r_185_);
lean_ctor_set(v___x_283_, 3, v_r_185_);
lean_ctor_set(v___x_283_, 2, v_v_279_);
lean_ctor_set(v___x_283_, 1, v_k_278_);
lean_ctor_set(v___x_283_, 0, v___x_186_);
v___x_287_ = v___x_283_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_294_, 1, v_k_278_);
lean_ctor_set(v_reuseFailAlloc_294_, 2, v_v_279_);
lean_ctor_set(v_reuseFailAlloc_294_, 3, v_r_185_);
lean_ctor_set(v_reuseFailAlloc_294_, 4, v_r_185_);
v___x_287_ = v_reuseFailAlloc_294_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v___x_289_; 
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 3, v_r_185_);
lean_ctor_set(v___x_265_, 0, v___x_186_);
v___x_289_ = v___x_265_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_k_182_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_v_183_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_r_185_);
lean_ctor_set(v_reuseFailAlloc_293_, 4, v_r_185_);
v___x_289_ = v_reuseFailAlloc_293_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
lean_object* v___x_291_; 
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 4, v___x_289_);
lean_ctor_set(v___x_189_, 3, v___x_287_);
lean_ctor_set(v___x_189_, 2, v_v_281_);
lean_ctor_set(v___x_189_, 1, v_k_280_);
lean_ctor_set(v___x_189_, 0, v___x_285_);
v___x_291_ = v___x_189_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_k_280_);
lean_ctor_set(v_reuseFailAlloc_292_, 2, v_v_281_);
lean_ctor_set(v_reuseFailAlloc_292_, 3, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_292_, 4, v___x_289_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
return v___x_291_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_185_))
{
lean_object* v_k_299_; lean_object* v_v_300_; lean_object* v___x_301_; lean_object* v___x_303_; 
lean_dec(v_size_181_);
v_k_299_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_k_299_);
v_v_300_ = lean_ctor_get(v___x_191_, 1);
lean_inc(v_v_300_);
lean_dec_ref(v___x_191_);
v___x_301_ = lean_unsigned_to_nat(3u);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 4, v_l_184_);
lean_ctor_set(v___x_265_, 2, v_v_300_);
lean_ctor_set(v___x_265_, 1, v_k_299_);
lean_ctor_set(v___x_265_, 0, v___x_186_);
v___x_303_ = v___x_265_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_k_299_);
lean_ctor_set(v_reuseFailAlloc_307_, 2, v_v_300_);
lean_ctor_set(v_reuseFailAlloc_307_, 3, v_l_184_);
lean_ctor_set(v_reuseFailAlloc_307_, 4, v_l_184_);
v___x_303_ = v_reuseFailAlloc_307_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
lean_object* v___x_305_; 
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 4, v_r_185_);
lean_ctor_set(v___x_189_, 3, v___x_303_);
lean_ctor_set(v___x_189_, 2, v_v_183_);
lean_ctor_set(v___x_189_, 1, v_k_182_);
lean_ctor_set(v___x_189_, 0, v___x_301_);
v___x_305_ = v___x_189_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_301_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_k_182_);
lean_ctor_set(v_reuseFailAlloc_306_, 2, v_v_183_);
lean_ctor_set(v_reuseFailAlloc_306_, 3, v___x_303_);
lean_ctor_set(v_reuseFailAlloc_306_, 4, v_r_185_);
v___x_305_ = v_reuseFailAlloc_306_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
return v___x_305_;
}
}
}
else
{
lean_object* v_k_308_; lean_object* v_v_309_; lean_object* v___x_311_; 
v_k_308_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_k_308_);
v_v_309_ = lean_ctor_get(v___x_191_, 1);
lean_inc(v_v_309_);
lean_dec_ref(v___x_191_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 3, v_r_185_);
v___x_311_ = v___x_265_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v_size_181_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v_k_182_);
lean_ctor_set(v_reuseFailAlloc_316_, 2, v_v_183_);
lean_ctor_set(v_reuseFailAlloc_316_, 3, v_r_185_);
lean_ctor_set(v_reuseFailAlloc_316_, 4, v_r_185_);
v___x_311_ = v_reuseFailAlloc_316_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
lean_object* v___x_312_; lean_object* v___x_314_; 
v___x_312_ = lean_unsigned_to_nat(2u);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 4, v___x_311_);
lean_ctor_set(v___x_189_, 3, v_r_185_);
lean_ctor_set(v___x_189_, 2, v_v_309_);
lean_ctor_set(v___x_189_, 1, v_k_308_);
lean_ctor_set(v___x_189_, 0, v___x_312_);
v___x_314_ = v___x_189_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_312_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_k_308_);
lean_ctor_set(v_reuseFailAlloc_315_, 2, v_v_309_);
lean_ctor_set(v_reuseFailAlloc_315_, 3, v_r_185_);
lean_ctor_set(v_reuseFailAlloc_315_, 4, v___x_311_);
v___x_314_ = v_reuseFailAlloc_315_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
return v___x_314_;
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
lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_472_; 
lean_inc(v_r_185_);
lean_inc(v_v_183_);
lean_inc(v_k_182_);
v_isSharedCheck_472_ = !lean_is_exclusive(v_r_6_);
if (v_isSharedCheck_472_ == 0)
{
lean_object* v_unused_473_; lean_object* v_unused_474_; lean_object* v_unused_475_; lean_object* v_unused_476_; lean_object* v_unused_477_; 
v_unused_473_ = lean_ctor_get(v_r_6_, 4);
lean_dec(v_unused_473_);
v_unused_474_ = lean_ctor_get(v_r_6_, 3);
lean_dec(v_unused_474_);
v_unused_475_ = lean_ctor_get(v_r_6_, 2);
lean_dec(v_unused_475_);
v_unused_476_ = lean_ctor_get(v_r_6_, 1);
lean_dec(v_unused_476_);
v_unused_477_ = lean_ctor_get(v_r_6_, 0);
lean_dec(v_unused_477_);
v___x_330_ = v_r_6_;
v_isShared_331_ = v_isSharedCheck_472_;
goto v_resetjp_329_;
}
else
{
lean_dec(v_r_6_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_472_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_332_; lean_object* v_tree_333_; 
v___x_332_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_182_, v_v_183_, v_l_184_, v_r_185_);
v_tree_333_ = lean_ctor_get(v___x_332_, 2);
if (!lean_is_scalar(v_tree_333_))
{
lean_object* v_k_334_; lean_object* v_v_335_; lean_object* v_size_336_; lean_object* v___x_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
lean_inc_ref(v_tree_333_);
v_k_334_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_k_334_);
v_v_335_ = lean_ctor_get(v___x_332_, 1);
lean_inc(v_v_335_);
lean_dec_ref(v___x_332_);
v_size_336_ = lean_ctor_get(v_tree_333_, 0);
v___x_337_ = lean_unsigned_to_nat(3u);
v___x_338_ = lean_nat_mul(v___x_337_, v_size_336_);
v___x_339_ = lean_nat_dec_lt(v___x_338_, v_size_176_);
lean_dec(v___x_338_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_343_; 
lean_dec(v_r_180_);
v___x_340_ = lean_nat_add(v___x_186_, v_size_176_);
v___x_341_ = lean_nat_add(v___x_340_, v_size_336_);
lean_dec(v___x_340_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 4, v_tree_333_);
lean_ctor_set(v___x_330_, 3, v_l_5_);
lean_ctor_set(v___x_330_, 2, v_v_335_);
lean_ctor_set(v___x_330_, 1, v_k_334_);
lean_ctor_set(v___x_330_, 0, v___x_341_);
v___x_343_ = v___x_330_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v___x_341_);
lean_ctor_set(v_reuseFailAlloc_344_, 1, v_k_334_);
lean_ctor_set(v_reuseFailAlloc_344_, 2, v_v_335_);
lean_ctor_set(v_reuseFailAlloc_344_, 3, v_l_5_);
lean_ctor_set(v_reuseFailAlloc_344_, 4, v_tree_333_);
v___x_343_ = v_reuseFailAlloc_344_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
return v___x_343_;
}
}
else
{
lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_401_; 
lean_inc(v_l_179_);
lean_inc(v_v_178_);
lean_inc(v_k_177_);
lean_inc(v_size_176_);
v_isSharedCheck_401_ = !lean_is_exclusive(v_l_5_);
if (v_isSharedCheck_401_ == 0)
{
lean_object* v_unused_402_; lean_object* v_unused_403_; lean_object* v_unused_404_; lean_object* v_unused_405_; lean_object* v_unused_406_; 
v_unused_402_ = lean_ctor_get(v_l_5_, 4);
lean_dec(v_unused_402_);
v_unused_403_ = lean_ctor_get(v_l_5_, 3);
lean_dec(v_unused_403_);
v_unused_404_ = lean_ctor_get(v_l_5_, 2);
lean_dec(v_unused_404_);
v_unused_405_ = lean_ctor_get(v_l_5_, 1);
lean_dec(v_unused_405_);
v_unused_406_ = lean_ctor_get(v_l_5_, 0);
lean_dec(v_unused_406_);
v___x_346_ = v_l_5_;
v_isShared_347_ = v_isSharedCheck_401_;
goto v_resetjp_345_;
}
else
{
lean_dec(v_l_5_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_401_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v_size_348_; lean_object* v_size_349_; lean_object* v_k_350_; lean_object* v_v_351_; lean_object* v_l_352_; lean_object* v_r_353_; lean_object* v___x_354_; lean_object* v___x_355_; uint8_t v___x_356_; 
v_size_348_ = lean_ctor_get(v_l_179_, 0);
v_size_349_ = lean_ctor_get(v_r_180_, 0);
v_k_350_ = lean_ctor_get(v_r_180_, 1);
v_v_351_ = lean_ctor_get(v_r_180_, 2);
v_l_352_ = lean_ctor_get(v_r_180_, 3);
v_r_353_ = lean_ctor_get(v_r_180_, 4);
v___x_354_ = lean_unsigned_to_nat(2u);
v___x_355_ = lean_nat_mul(v___x_354_, v_size_348_);
v___x_356_ = lean_nat_dec_lt(v_size_349_, v___x_355_);
lean_dec(v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_385_; 
lean_inc(v_r_353_);
lean_inc(v_l_352_);
lean_inc(v_v_351_);
lean_inc(v_k_350_);
v_isSharedCheck_385_ = !lean_is_exclusive(v_r_180_);
if (v_isSharedCheck_385_ == 0)
{
lean_object* v_unused_386_; lean_object* v_unused_387_; lean_object* v_unused_388_; lean_object* v_unused_389_; lean_object* v_unused_390_; 
v_unused_386_ = lean_ctor_get(v_r_180_, 4);
lean_dec(v_unused_386_);
v_unused_387_ = lean_ctor_get(v_r_180_, 3);
lean_dec(v_unused_387_);
v_unused_388_ = lean_ctor_get(v_r_180_, 2);
lean_dec(v_unused_388_);
v_unused_389_ = lean_ctor_get(v_r_180_, 1);
lean_dec(v_unused_389_);
v_unused_390_ = lean_ctor_get(v_r_180_, 0);
lean_dec(v_unused_390_);
v___x_358_ = v_r_180_;
v_isShared_359_ = v_isSharedCheck_385_;
goto v_resetjp_357_;
}
else
{
lean_dec(v_r_180_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_385_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___y_363_; lean_object* v___y_364_; lean_object* v___y_365_; lean_object* v___x_373_; lean_object* v___y_375_; 
v___x_360_ = lean_nat_add(v___x_186_, v_size_176_);
lean_dec(v_size_176_);
v___x_361_ = lean_nat_add(v___x_360_, v_size_336_);
lean_dec(v___x_360_);
v___x_373_ = lean_nat_add(v___x_186_, v_size_348_);
if (!lean_is_scalar(v_l_352_))
{
lean_object* v_size_383_; 
v_size_383_ = lean_ctor_get(v_l_352_, 0);
lean_inc(v_size_383_);
v___y_375_ = v_size_383_;
goto v___jp_374_;
}
else
{
lean_object* v___x_384_; 
v___x_384_ = lean_unsigned_to_nat(0u);
v___y_375_ = v___x_384_;
goto v___jp_374_;
}
v___jp_362_:
{
lean_object* v___x_366_; lean_object* v___x_368_; 
v___x_366_ = lean_nat_add(v___y_364_, v___y_365_);
lean_dec(v___y_365_);
lean_dec(v___y_364_);
if (v_isShared_359_ == 0)
{
lean_ctor_set(v___x_358_, 4, v_tree_333_);
lean_ctor_set(v___x_358_, 3, v_r_353_);
lean_ctor_set(v___x_358_, 2, v_v_335_);
lean_ctor_set(v___x_358_, 1, v_k_334_);
lean_ctor_set(v___x_358_, 0, v___x_366_);
v___x_368_ = v___x_358_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_372_, 1, v_k_334_);
lean_ctor_set(v_reuseFailAlloc_372_, 2, v_v_335_);
lean_ctor_set(v_reuseFailAlloc_372_, 3, v_r_353_);
lean_ctor_set(v_reuseFailAlloc_372_, 4, v_tree_333_);
v___x_368_ = v_reuseFailAlloc_372_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
lean_object* v___x_370_; 
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 4, v___x_368_);
lean_ctor_set(v___x_330_, 3, v___y_363_);
lean_ctor_set(v___x_330_, 2, v_v_351_);
lean_ctor_set(v___x_330_, 1, v_k_350_);
lean_ctor_set(v___x_330_, 0, v___x_361_);
v___x_370_ = v___x_330_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v___x_361_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v_k_350_);
lean_ctor_set(v_reuseFailAlloc_371_, 2, v_v_351_);
lean_ctor_set(v_reuseFailAlloc_371_, 3, v___y_363_);
lean_ctor_set(v_reuseFailAlloc_371_, 4, v___x_368_);
v___x_370_ = v_reuseFailAlloc_371_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
return v___x_370_;
}
}
}
v___jp_374_:
{
lean_object* v___x_376_; lean_object* v___x_378_; 
v___x_376_ = lean_nat_add(v___x_373_, v___y_375_);
lean_dec(v___y_375_);
lean_dec(v___x_373_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 4, v_l_352_);
lean_ctor_set(v___x_346_, 0, v___x_376_);
v___x_378_ = v___x_346_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v_k_177_);
lean_ctor_set(v_reuseFailAlloc_382_, 2, v_v_178_);
lean_ctor_set(v_reuseFailAlloc_382_, 3, v_l_179_);
lean_ctor_set(v_reuseFailAlloc_382_, 4, v_l_352_);
v___x_378_ = v_reuseFailAlloc_382_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_379_; 
v___x_379_ = lean_nat_add(v___x_186_, v_size_336_);
if (!lean_is_scalar(v_r_353_))
{
lean_object* v_size_380_; 
v_size_380_ = lean_ctor_get(v_r_353_, 0);
lean_inc(v_size_380_);
v___y_363_ = v___x_378_;
v___y_364_ = v___x_379_;
v___y_365_ = v_size_380_;
goto v___jp_362_;
}
else
{
lean_object* v___x_381_; 
v___x_381_ = lean_unsigned_to_nat(0u);
v___y_363_ = v___x_378_;
v___y_364_ = v___x_379_;
v___y_365_ = v___x_381_;
goto v___jp_362_;
}
}
}
}
}
else
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_396_; 
v___x_391_ = lean_nat_add(v___x_186_, v_size_176_);
lean_dec(v_size_176_);
v___x_392_ = lean_nat_add(v___x_391_, v_size_336_);
lean_dec(v___x_391_);
v___x_393_ = lean_nat_add(v___x_186_, v_size_336_);
v___x_394_ = lean_nat_add(v___x_393_, v_size_349_);
lean_dec(v___x_393_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 4, v_tree_333_);
lean_ctor_set(v___x_330_, 3, v_r_180_);
lean_ctor_set(v___x_330_, 2, v_v_335_);
lean_ctor_set(v___x_330_, 1, v_k_334_);
lean_ctor_set(v___x_330_, 0, v___x_394_);
v___x_396_ = v___x_330_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v___x_394_);
lean_ctor_set(v_reuseFailAlloc_400_, 1, v_k_334_);
lean_ctor_set(v_reuseFailAlloc_400_, 2, v_v_335_);
lean_ctor_set(v_reuseFailAlloc_400_, 3, v_r_180_);
lean_ctor_set(v_reuseFailAlloc_400_, 4, v_tree_333_);
v___x_396_ = v_reuseFailAlloc_400_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
lean_object* v___x_398_; 
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 4, v___x_396_);
lean_ctor_set(v___x_346_, 0, v___x_392_);
v___x_398_ = v___x_346_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_392_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v_k_177_);
lean_ctor_set(v_reuseFailAlloc_399_, 2, v_v_178_);
lean_ctor_set(v_reuseFailAlloc_399_, 3, v_l_179_);
lean_ctor_set(v_reuseFailAlloc_399_, 4, v___x_396_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_179_))
{
lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_430_; 
lean_inc_ref(v_l_179_);
lean_inc(v_v_178_);
lean_inc(v_k_177_);
lean_inc(v_size_176_);
v_isSharedCheck_430_ = !lean_is_exclusive(v_l_5_);
if (v_isSharedCheck_430_ == 0)
{
lean_object* v_unused_431_; lean_object* v_unused_432_; lean_object* v_unused_433_; lean_object* v_unused_434_; lean_object* v_unused_435_; 
v_unused_431_ = lean_ctor_get(v_l_5_, 4);
lean_dec(v_unused_431_);
v_unused_432_ = lean_ctor_get(v_l_5_, 3);
lean_dec(v_unused_432_);
v_unused_433_ = lean_ctor_get(v_l_5_, 2);
lean_dec(v_unused_433_);
v_unused_434_ = lean_ctor_get(v_l_5_, 1);
lean_dec(v_unused_434_);
v_unused_435_ = lean_ctor_get(v_l_5_, 0);
lean_dec(v_unused_435_);
v___x_408_ = v_l_5_;
v_isShared_409_ = v_isSharedCheck_430_;
goto v_resetjp_407_;
}
else
{
lean_dec(v_l_5_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_430_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
if (!lean_is_scalar(v_r_180_))
{
lean_object* v_k_410_; lean_object* v_v_411_; lean_object* v_size_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_416_; 
lean_inc(v_tree_333_);
v_k_410_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_k_410_);
v_v_411_ = lean_ctor_get(v___x_332_, 1);
lean_inc(v_v_411_);
lean_dec_ref(v___x_332_);
v_size_412_ = lean_ctor_get(v_r_180_, 0);
v___x_413_ = lean_nat_add(v___x_186_, v_size_176_);
lean_dec(v_size_176_);
v___x_414_ = lean_nat_add(v___x_186_, v_size_412_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 4, v_tree_333_);
lean_ctor_set(v___x_330_, 3, v_r_180_);
lean_ctor_set(v___x_330_, 2, v_v_411_);
lean_ctor_set(v___x_330_, 1, v_k_410_);
lean_ctor_set(v___x_330_, 0, v___x_414_);
v___x_416_ = v___x_330_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v___x_414_);
lean_ctor_set(v_reuseFailAlloc_420_, 1, v_k_410_);
lean_ctor_set(v_reuseFailAlloc_420_, 2, v_v_411_);
lean_ctor_set(v_reuseFailAlloc_420_, 3, v_r_180_);
lean_ctor_set(v_reuseFailAlloc_420_, 4, v_tree_333_);
v___x_416_ = v_reuseFailAlloc_420_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
lean_object* v___x_418_; 
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 4, v___x_416_);
lean_ctor_set(v___x_408_, 0, v___x_413_);
v___x_418_ = v___x_408_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v___x_413_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_k_177_);
lean_ctor_set(v_reuseFailAlloc_419_, 2, v_v_178_);
lean_ctor_set(v_reuseFailAlloc_419_, 3, v_l_179_);
lean_ctor_set(v_reuseFailAlloc_419_, 4, v___x_416_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
else
{
lean_object* v_k_421_; lean_object* v_v_422_; lean_object* v___x_423_; lean_object* v___x_425_; 
lean_dec(v_size_176_);
v_k_421_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_k_421_);
v_v_422_ = lean_ctor_get(v___x_332_, 1);
lean_inc(v_v_422_);
lean_dec_ref(v___x_332_);
v___x_423_ = lean_unsigned_to_nat(3u);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 4, v_r_180_);
lean_ctor_set(v___x_330_, 3, v_r_180_);
lean_ctor_set(v___x_330_, 2, v_v_422_);
lean_ctor_set(v___x_330_, 1, v_k_421_);
lean_ctor_set(v___x_330_, 0, v___x_186_);
v___x_425_ = v___x_330_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v_k_421_);
lean_ctor_set(v_reuseFailAlloc_429_, 2, v_v_422_);
lean_ctor_set(v_reuseFailAlloc_429_, 3, v_r_180_);
lean_ctor_set(v_reuseFailAlloc_429_, 4, v_r_180_);
v___x_425_ = v_reuseFailAlloc_429_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
lean_object* v___x_427_; 
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 4, v___x_425_);
lean_ctor_set(v___x_408_, 0, v___x_423_);
v___x_427_ = v___x_408_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v___x_423_);
lean_ctor_set(v_reuseFailAlloc_428_, 1, v_k_177_);
lean_ctor_set(v_reuseFailAlloc_428_, 2, v_v_178_);
lean_ctor_set(v_reuseFailAlloc_428_, 3, v_l_179_);
lean_ctor_set(v_reuseFailAlloc_428_, 4, v___x_425_);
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
else
{
if (!lean_is_scalar(v_r_180_))
{
lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_460_; 
lean_inc(v_l_179_);
lean_inc(v_v_178_);
lean_inc(v_k_177_);
v_isSharedCheck_460_ = !lean_is_exclusive(v_l_5_);
if (v_isSharedCheck_460_ == 0)
{
lean_object* v_unused_461_; lean_object* v_unused_462_; lean_object* v_unused_463_; lean_object* v_unused_464_; lean_object* v_unused_465_; 
v_unused_461_ = lean_ctor_get(v_l_5_, 4);
lean_dec(v_unused_461_);
v_unused_462_ = lean_ctor_get(v_l_5_, 3);
lean_dec(v_unused_462_);
v_unused_463_ = lean_ctor_get(v_l_5_, 2);
lean_dec(v_unused_463_);
v_unused_464_ = lean_ctor_get(v_l_5_, 1);
lean_dec(v_unused_464_);
v_unused_465_ = lean_ctor_get(v_l_5_, 0);
lean_dec(v_unused_465_);
v___x_437_ = v_l_5_;
v_isShared_438_ = v_isSharedCheck_460_;
goto v_resetjp_436_;
}
else
{
lean_dec(v_l_5_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_460_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v_k_439_; lean_object* v_v_440_; lean_object* v_k_441_; lean_object* v_v_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_456_; 
v_k_439_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_k_439_);
v_v_440_ = lean_ctor_get(v___x_332_, 1);
lean_inc(v_v_440_);
lean_dec_ref(v___x_332_);
v_k_441_ = lean_ctor_get(v_r_180_, 1);
v_v_442_ = lean_ctor_get(v_r_180_, 2);
v_isSharedCheck_456_ = !lean_is_exclusive(v_r_180_);
if (v_isSharedCheck_456_ == 0)
{
lean_object* v_unused_457_; lean_object* v_unused_458_; lean_object* v_unused_459_; 
v_unused_457_ = lean_ctor_get(v_r_180_, 4);
lean_dec(v_unused_457_);
v_unused_458_ = lean_ctor_get(v_r_180_, 3);
lean_dec(v_unused_458_);
v_unused_459_ = lean_ctor_get(v_r_180_, 0);
lean_dec(v_unused_459_);
v___x_444_ = v_r_180_;
v_isShared_445_ = v_isSharedCheck_456_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_v_442_);
lean_inc(v_k_441_);
lean_dec(v_r_180_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_456_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v___x_446_; lean_object* v___x_448_; 
v___x_446_ = lean_unsigned_to_nat(3u);
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 4, v_l_179_);
lean_ctor_set(v___x_444_, 3, v_l_179_);
lean_ctor_set(v___x_444_, 2, v_v_178_);
lean_ctor_set(v___x_444_, 1, v_k_177_);
lean_ctor_set(v___x_444_, 0, v___x_186_);
v___x_448_ = v___x_444_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_455_, 1, v_k_177_);
lean_ctor_set(v_reuseFailAlloc_455_, 2, v_v_178_);
lean_ctor_set(v_reuseFailAlloc_455_, 3, v_l_179_);
lean_ctor_set(v_reuseFailAlloc_455_, 4, v_l_179_);
v___x_448_ = v_reuseFailAlloc_455_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
lean_object* v___x_450_; 
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 4, v_l_179_);
lean_ctor_set(v___x_330_, 3, v_l_179_);
lean_ctor_set(v___x_330_, 2, v_v_440_);
lean_ctor_set(v___x_330_, 1, v_k_439_);
lean_ctor_set(v___x_330_, 0, v___x_186_);
v___x_450_ = v___x_330_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v_k_439_);
lean_ctor_set(v_reuseFailAlloc_454_, 2, v_v_440_);
lean_ctor_set(v_reuseFailAlloc_454_, 3, v_l_179_);
lean_ctor_set(v_reuseFailAlloc_454_, 4, v_l_179_);
v___x_450_ = v_reuseFailAlloc_454_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
lean_object* v___x_452_; 
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 4, v___x_450_);
lean_ctor_set(v___x_437_, 3, v___x_448_);
lean_ctor_set(v___x_437_, 2, v_v_442_);
lean_ctor_set(v___x_437_, 1, v_k_441_);
lean_ctor_set(v___x_437_, 0, v___x_446_);
v___x_452_ = v___x_437_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_446_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v_k_441_);
lean_ctor_set(v_reuseFailAlloc_453_, 2, v_v_442_);
lean_ctor_set(v_reuseFailAlloc_453_, 3, v___x_448_);
lean_ctor_set(v_reuseFailAlloc_453_, 4, v___x_450_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
}
}
}
}
else
{
lean_object* v_k_466_; lean_object* v_v_467_; lean_object* v___x_468_; lean_object* v___x_470_; 
v_k_466_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_k_466_);
v_v_467_ = lean_ctor_get(v___x_332_, 1);
lean_inc(v_v_467_);
lean_dec_ref(v___x_332_);
v___x_468_ = lean_unsigned_to_nat(2u);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 4, v_r_180_);
lean_ctor_set(v___x_330_, 3, v_l_5_);
lean_ctor_set(v___x_330_, 2, v_v_467_);
lean_ctor_set(v___x_330_, 1, v_k_466_);
lean_ctor_set(v___x_330_, 0, v___x_468_);
v___x_470_ = v___x_330_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v___x_468_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v_k_466_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v_v_467_);
lean_ctor_set(v_reuseFailAlloc_471_, 3, v_l_5_);
lean_ctor_set(v_reuseFailAlloc_471_, 4, v_r_180_);
v___x_470_ = v_reuseFailAlloc_471_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
return v___x_470_;
}
}
}
}
}
}
}
else
{
return v_l_5_;
}
}
else
{
return v_r_6_;
}
}
case 2:
{
lean_object* v_impl_478_; lean_object* v___x_479_; 
v_impl_478_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_k_1_, v_r_6_);
v___x_479_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_478_))
{
if (!lean_is_scalar(v_l_5_))
{
lean_object* v_size_480_; lean_object* v_size_481_; lean_object* v_k_482_; lean_object* v_v_483_; lean_object* v_l_484_; lean_object* v_r_485_; lean_object* v___x_486_; lean_object* v___x_487_; uint8_t v___x_488_; 
v_size_480_ = lean_ctor_get(v_impl_478_, 0);
v_size_481_ = lean_ctor_get(v_l_5_, 0);
v_k_482_ = lean_ctor_get(v_l_5_, 1);
v_v_483_ = lean_ctor_get(v_l_5_, 2);
v_l_484_ = lean_ctor_get(v_l_5_, 3);
v_r_485_ = lean_ctor_get(v_l_5_, 4);
lean_inc(v_r_485_);
v___x_486_ = lean_unsigned_to_nat(3u);
v___x_487_ = lean_nat_mul(v___x_486_, v_size_480_);
v___x_488_ = lean_nat_dec_lt(v___x_487_, v_size_481_);
lean_dec(v___x_487_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_492_; 
lean_dec(v_r_485_);
v___x_489_ = lean_nat_add(v___x_479_, v_size_481_);
v___x_490_ = lean_nat_add(v___x_489_, v_size_480_);
lean_dec(v___x_489_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v_impl_478_);
lean_ctor_set(v___x_8_, 0, v___x_490_);
v___x_492_ = v___x_8_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v___x_490_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_493_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_493_, 3, v_l_5_);
lean_ctor_set(v_reuseFailAlloc_493_, 4, v_impl_478_);
v___x_492_ = v_reuseFailAlloc_493_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
return v___x_492_;
}
}
else
{
lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_550_; 
lean_inc(v_l_484_);
lean_inc(v_v_483_);
lean_inc(v_k_482_);
lean_inc(v_size_481_);
v_isSharedCheck_550_ = !lean_is_exclusive(v_l_5_);
if (v_isSharedCheck_550_ == 0)
{
lean_object* v_unused_551_; lean_object* v_unused_552_; lean_object* v_unused_553_; lean_object* v_unused_554_; lean_object* v_unused_555_; 
v_unused_551_ = lean_ctor_get(v_l_5_, 4);
lean_dec(v_unused_551_);
v_unused_552_ = lean_ctor_get(v_l_5_, 3);
lean_dec(v_unused_552_);
v_unused_553_ = lean_ctor_get(v_l_5_, 2);
lean_dec(v_unused_553_);
v_unused_554_ = lean_ctor_get(v_l_5_, 1);
lean_dec(v_unused_554_);
v_unused_555_ = lean_ctor_get(v_l_5_, 0);
lean_dec(v_unused_555_);
v___x_495_ = v_l_5_;
v_isShared_496_ = v_isSharedCheck_550_;
goto v_resetjp_494_;
}
else
{
lean_dec(v_l_5_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_550_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v_size_497_; lean_object* v_size_498_; lean_object* v_k_499_; lean_object* v_v_500_; lean_object* v_l_501_; lean_object* v_r_502_; lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v___x_505_; 
v_size_497_ = lean_ctor_get(v_l_484_, 0);
v_size_498_ = lean_ctor_get(v_r_485_, 0);
v_k_499_ = lean_ctor_get(v_r_485_, 1);
v_v_500_ = lean_ctor_get(v_r_485_, 2);
v_l_501_ = lean_ctor_get(v_r_485_, 3);
v_r_502_ = lean_ctor_get(v_r_485_, 4);
v___x_503_ = lean_unsigned_to_nat(2u);
v___x_504_ = lean_nat_mul(v___x_503_, v_size_497_);
v___x_505_ = lean_nat_dec_lt(v_size_498_, v___x_504_);
lean_dec(v___x_504_);
if (v___x_505_ == 0)
{
lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_534_; 
lean_inc(v_r_502_);
lean_inc(v_l_501_);
lean_inc(v_v_500_);
lean_inc(v_k_499_);
v_isSharedCheck_534_ = !lean_is_exclusive(v_r_485_);
if (v_isSharedCheck_534_ == 0)
{
lean_object* v_unused_535_; lean_object* v_unused_536_; lean_object* v_unused_537_; lean_object* v_unused_538_; lean_object* v_unused_539_; 
v_unused_535_ = lean_ctor_get(v_r_485_, 4);
lean_dec(v_unused_535_);
v_unused_536_ = lean_ctor_get(v_r_485_, 3);
lean_dec(v_unused_536_);
v_unused_537_ = lean_ctor_get(v_r_485_, 2);
lean_dec(v_unused_537_);
v_unused_538_ = lean_ctor_get(v_r_485_, 1);
lean_dec(v_unused_538_);
v_unused_539_ = lean_ctor_get(v_r_485_, 0);
lean_dec(v_unused_539_);
v___x_507_ = v_r_485_;
v_isShared_508_ = v_isSharedCheck_534_;
goto v_resetjp_506_;
}
else
{
lean_dec(v_r_485_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_534_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___y_512_; lean_object* v___y_513_; lean_object* v___y_514_; lean_object* v___x_522_; lean_object* v___y_524_; 
v___x_509_ = lean_nat_add(v___x_479_, v_size_481_);
lean_dec(v_size_481_);
v___x_510_ = lean_nat_add(v___x_509_, v_size_480_);
lean_dec(v___x_509_);
v___x_522_ = lean_nat_add(v___x_479_, v_size_497_);
if (!lean_is_scalar(v_l_501_))
{
lean_object* v_size_532_; 
v_size_532_ = lean_ctor_get(v_l_501_, 0);
lean_inc(v_size_532_);
v___y_524_ = v_size_532_;
goto v___jp_523_;
}
else
{
lean_object* v___x_533_; 
v___x_533_ = lean_unsigned_to_nat(0u);
v___y_524_ = v___x_533_;
goto v___jp_523_;
}
v___jp_511_:
{
lean_object* v___x_515_; lean_object* v___x_517_; 
v___x_515_ = lean_nat_add(v___y_513_, v___y_514_);
lean_dec(v___y_514_);
lean_dec(v___y_513_);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 4, v_impl_478_);
lean_ctor_set(v___x_507_, 3, v_r_502_);
lean_ctor_set(v___x_507_, 2, v_v_4_);
lean_ctor_set(v___x_507_, 1, v_k_3_);
lean_ctor_set(v___x_507_, 0, v___x_515_);
v___x_517_ = v___x_507_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_521_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_521_, 3, v_r_502_);
lean_ctor_set(v_reuseFailAlloc_521_, 4, v_impl_478_);
v___x_517_ = v_reuseFailAlloc_521_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_519_; 
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 4, v___x_517_);
lean_ctor_set(v___x_495_, 3, v___y_512_);
lean_ctor_set(v___x_495_, 2, v_v_500_);
lean_ctor_set(v___x_495_, 1, v_k_499_);
lean_ctor_set(v___x_495_, 0, v___x_510_);
v___x_519_ = v___x_495_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v___x_510_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_k_499_);
lean_ctor_set(v_reuseFailAlloc_520_, 2, v_v_500_);
lean_ctor_set(v_reuseFailAlloc_520_, 3, v___y_512_);
lean_ctor_set(v_reuseFailAlloc_520_, 4, v___x_517_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
return v___x_519_;
}
}
}
v___jp_523_:
{
lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_525_ = lean_nat_add(v___x_522_, v___y_524_);
lean_dec(v___y_524_);
lean_dec(v___x_522_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v_l_501_);
lean_ctor_set(v___x_8_, 3, v_l_484_);
lean_ctor_set(v___x_8_, 2, v_v_483_);
lean_ctor_set(v___x_8_, 1, v_k_482_);
lean_ctor_set(v___x_8_, 0, v___x_525_);
v___x_527_ = v___x_8_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v___x_525_);
lean_ctor_set(v_reuseFailAlloc_531_, 1, v_k_482_);
lean_ctor_set(v_reuseFailAlloc_531_, 2, v_v_483_);
lean_ctor_set(v_reuseFailAlloc_531_, 3, v_l_484_);
lean_ctor_set(v_reuseFailAlloc_531_, 4, v_l_501_);
v___x_527_ = v_reuseFailAlloc_531_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
lean_object* v___x_528_; 
v___x_528_ = lean_nat_add(v___x_479_, v_size_480_);
if (!lean_is_scalar(v_r_502_))
{
lean_object* v_size_529_; 
v_size_529_ = lean_ctor_get(v_r_502_, 0);
lean_inc(v_size_529_);
v___y_512_ = v___x_527_;
v___y_513_ = v___x_528_;
v___y_514_ = v_size_529_;
goto v___jp_511_;
}
else
{
lean_object* v___x_530_; 
v___x_530_ = lean_unsigned_to_nat(0u);
v___y_512_ = v___x_527_;
v___y_513_ = v___x_528_;
v___y_514_ = v___x_530_;
goto v___jp_511_;
}
}
}
}
}
else
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_540_ = lean_nat_add(v___x_479_, v_size_481_);
lean_dec(v_size_481_);
v___x_541_ = lean_nat_add(v___x_540_, v_size_480_);
lean_dec(v___x_540_);
v___x_542_ = lean_nat_add(v___x_479_, v_size_480_);
v___x_543_ = lean_nat_add(v___x_542_, v_size_498_);
lean_dec(v___x_542_);
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 4, v_impl_478_);
lean_ctor_set(v___x_495_, 3, v_r_485_);
lean_ctor_set(v___x_495_, 2, v_v_4_);
lean_ctor_set(v___x_495_, 1, v_k_3_);
lean_ctor_set(v___x_495_, 0, v___x_543_);
v___x_545_ = v___x_495_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v___x_543_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_549_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_549_, 3, v_r_485_);
lean_ctor_set(v_reuseFailAlloc_549_, 4, v_impl_478_);
v___x_545_ = v_reuseFailAlloc_549_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
lean_object* v___x_547_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v___x_545_);
lean_ctor_set(v___x_8_, 3, v_l_484_);
lean_ctor_set(v___x_8_, 2, v_v_483_);
lean_ctor_set(v___x_8_, 1, v_k_482_);
lean_ctor_set(v___x_8_, 0, v___x_541_);
v___x_547_ = v___x_8_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_541_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v_k_482_);
lean_ctor_set(v_reuseFailAlloc_548_, 2, v_v_483_);
lean_ctor_set(v_reuseFailAlloc_548_, 3, v_l_484_);
lean_ctor_set(v_reuseFailAlloc_548_, 4, v___x_545_);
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
}
}
else
{
lean_object* v_size_556_; lean_object* v___x_557_; lean_object* v___x_559_; 
v_size_556_ = lean_ctor_get(v_impl_478_, 0);
v___x_557_ = lean_nat_add(v___x_479_, v_size_556_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v_impl_478_);
lean_ctor_set(v___x_8_, 0, v___x_557_);
v___x_559_ = v___x_8_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_557_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_560_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_560_, 3, v_l_5_);
lean_ctor_set(v_reuseFailAlloc_560_, 4, v_impl_478_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
else
{
if (!lean_is_scalar(v_l_5_))
{
lean_object* v_l_561_; 
v_l_561_ = lean_ctor_get(v_l_5_, 3);
if (!lean_is_scalar(v_l_561_))
{
lean_object* v_r_562_; 
lean_inc_ref(v_l_561_);
v_r_562_ = lean_ctor_get(v_l_5_, 4);
lean_inc(v_r_562_);
if (!lean_is_scalar(v_r_562_))
{
lean_object* v_size_563_; lean_object* v_k_564_; lean_object* v_v_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_578_; 
v_size_563_ = lean_ctor_get(v_l_5_, 0);
v_k_564_ = lean_ctor_get(v_l_5_, 1);
v_v_565_ = lean_ctor_get(v_l_5_, 2);
v_isSharedCheck_578_ = !lean_is_exclusive(v_l_5_);
if (v_isSharedCheck_578_ == 0)
{
lean_object* v_unused_579_; lean_object* v_unused_580_; 
v_unused_579_ = lean_ctor_get(v_l_5_, 4);
lean_dec(v_unused_579_);
v_unused_580_ = lean_ctor_get(v_l_5_, 3);
lean_dec(v_unused_580_);
v___x_567_ = v_l_5_;
v_isShared_568_ = v_isSharedCheck_578_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_v_565_);
lean_inc(v_k_564_);
lean_inc(v_size_563_);
lean_dec(v_l_5_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_578_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v_size_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_573_; 
v_size_569_ = lean_ctor_get(v_r_562_, 0);
v___x_570_ = lean_nat_add(v___x_479_, v_size_563_);
lean_dec(v_size_563_);
v___x_571_ = lean_nat_add(v___x_479_, v_size_569_);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 4, v_impl_478_);
lean_ctor_set(v___x_567_, 3, v_r_562_);
lean_ctor_set(v___x_567_, 2, v_v_4_);
lean_ctor_set(v___x_567_, 1, v_k_3_);
lean_ctor_set(v___x_567_, 0, v___x_571_);
v___x_573_ = v___x_567_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v___x_571_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_577_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_577_, 3, v_r_562_);
lean_ctor_set(v_reuseFailAlloc_577_, 4, v_impl_478_);
v___x_573_ = v_reuseFailAlloc_577_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
lean_object* v___x_575_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v___x_573_);
lean_ctor_set(v___x_8_, 3, v_l_561_);
lean_ctor_set(v___x_8_, 2, v_v_565_);
lean_ctor_set(v___x_8_, 1, v_k_564_);
lean_ctor_set(v___x_8_, 0, v___x_570_);
v___x_575_ = v___x_8_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_570_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_k_564_);
lean_ctor_set(v_reuseFailAlloc_576_, 2, v_v_565_);
lean_ctor_set(v_reuseFailAlloc_576_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_576_, 4, v___x_573_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
}
}
else
{
lean_object* v_k_581_; lean_object* v_v_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_593_; 
v_k_581_ = lean_ctor_get(v_l_5_, 1);
v_v_582_ = lean_ctor_get(v_l_5_, 2);
v_isSharedCheck_593_ = !lean_is_exclusive(v_l_5_);
if (v_isSharedCheck_593_ == 0)
{
lean_object* v_unused_594_; lean_object* v_unused_595_; lean_object* v_unused_596_; 
v_unused_594_ = lean_ctor_get(v_l_5_, 4);
lean_dec(v_unused_594_);
v_unused_595_ = lean_ctor_get(v_l_5_, 3);
lean_dec(v_unused_595_);
v_unused_596_ = lean_ctor_get(v_l_5_, 0);
lean_dec(v_unused_596_);
v___x_584_ = v_l_5_;
v_isShared_585_ = v_isSharedCheck_593_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_v_582_);
lean_inc(v_k_581_);
lean_dec(v_l_5_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_593_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_586_; lean_object* v___x_588_; 
v___x_586_ = lean_unsigned_to_nat(3u);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 3, v_r_562_);
lean_ctor_set(v___x_584_, 2, v_v_4_);
lean_ctor_set(v___x_584_, 1, v_k_3_);
lean_ctor_set(v___x_584_, 0, v___x_479_);
v___x_588_ = v___x_584_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v___x_479_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_592_, 3, v_r_562_);
lean_ctor_set(v_reuseFailAlloc_592_, 4, v_r_562_);
v___x_588_ = v_reuseFailAlloc_592_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
lean_object* v___x_590_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v___x_588_);
lean_ctor_set(v___x_8_, 3, v_l_561_);
lean_ctor_set(v___x_8_, 2, v_v_582_);
lean_ctor_set(v___x_8_, 1, v_k_581_);
lean_ctor_set(v___x_8_, 0, v___x_586_);
v___x_590_ = v___x_8_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_586_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_k_581_);
lean_ctor_set(v_reuseFailAlloc_591_, 2, v_v_582_);
lean_ctor_set(v_reuseFailAlloc_591_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_591_, 4, v___x_588_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
}
}
}
else
{
lean_object* v_r_597_; 
v_r_597_ = lean_ctor_get(v_l_5_, 4);
lean_inc(v_r_597_);
if (!lean_is_scalar(v_r_597_))
{
lean_object* v_k_598_; lean_object* v_v_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_622_; 
lean_inc(v_l_561_);
v_k_598_ = lean_ctor_get(v_l_5_, 1);
v_v_599_ = lean_ctor_get(v_l_5_, 2);
v_isSharedCheck_622_ = !lean_is_exclusive(v_l_5_);
if (v_isSharedCheck_622_ == 0)
{
lean_object* v_unused_623_; lean_object* v_unused_624_; lean_object* v_unused_625_; 
v_unused_623_ = lean_ctor_get(v_l_5_, 4);
lean_dec(v_unused_623_);
v_unused_624_ = lean_ctor_get(v_l_5_, 3);
lean_dec(v_unused_624_);
v_unused_625_ = lean_ctor_get(v_l_5_, 0);
lean_dec(v_unused_625_);
v___x_601_ = v_l_5_;
v_isShared_602_ = v_isSharedCheck_622_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_v_599_);
lean_inc(v_k_598_);
lean_dec(v_l_5_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_622_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v_k_603_; lean_object* v_v_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_618_; 
v_k_603_ = lean_ctor_get(v_r_597_, 1);
v_v_604_ = lean_ctor_get(v_r_597_, 2);
v_isSharedCheck_618_ = !lean_is_exclusive(v_r_597_);
if (v_isSharedCheck_618_ == 0)
{
lean_object* v_unused_619_; lean_object* v_unused_620_; lean_object* v_unused_621_; 
v_unused_619_ = lean_ctor_get(v_r_597_, 4);
lean_dec(v_unused_619_);
v_unused_620_ = lean_ctor_get(v_r_597_, 3);
lean_dec(v_unused_620_);
v_unused_621_ = lean_ctor_get(v_r_597_, 0);
lean_dec(v_unused_621_);
v___x_606_ = v_r_597_;
v_isShared_607_ = v_isSharedCheck_618_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_v_604_);
lean_inc(v_k_603_);
lean_dec(v_r_597_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_618_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_608_; lean_object* v___x_610_; 
v___x_608_ = lean_unsigned_to_nat(3u);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_l_561_);
lean_ctor_set(v___x_606_, 3, v_l_561_);
lean_ctor_set(v___x_606_, 2, v_v_599_);
lean_ctor_set(v___x_606_, 1, v_k_598_);
lean_ctor_set(v___x_606_, 0, v___x_479_);
v___x_610_ = v___x_606_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v___x_479_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_617_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_617_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_617_, 4, v_l_561_);
v___x_610_ = v_reuseFailAlloc_617_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
lean_object* v___x_612_; 
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 4, v_l_561_);
lean_ctor_set(v___x_601_, 2, v_v_4_);
lean_ctor_set(v___x_601_, 1, v_k_3_);
lean_ctor_set(v___x_601_, 0, v___x_479_);
v___x_612_ = v___x_601_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_479_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_616_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_616_, 3, v_l_561_);
lean_ctor_set(v_reuseFailAlloc_616_, 4, v_l_561_);
v___x_612_ = v_reuseFailAlloc_616_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
lean_object* v___x_614_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v___x_612_);
lean_ctor_set(v___x_8_, 3, v___x_610_);
lean_ctor_set(v___x_8_, 2, v_v_604_);
lean_ctor_set(v___x_8_, 1, v_k_603_);
lean_ctor_set(v___x_8_, 0, v___x_608_);
v___x_614_ = v___x_8_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_615_, 1, v_k_603_);
lean_ctor_set(v_reuseFailAlloc_615_, 2, v_v_604_);
lean_ctor_set(v_reuseFailAlloc_615_, 3, v___x_610_);
lean_ctor_set(v_reuseFailAlloc_615_, 4, v___x_612_);
v___x_614_ = v_reuseFailAlloc_615_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
return v___x_614_;
}
}
}
}
}
}
else
{
lean_object* v___x_626_; lean_object* v___x_628_; 
v___x_626_ = lean_unsigned_to_nat(2u);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v_r_597_);
lean_ctor_set(v___x_8_, 0, v___x_626_);
v___x_628_ = v___x_8_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v___x_626_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_629_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_629_, 3, v_l_5_);
lean_ctor_set(v_reuseFailAlloc_629_, 4, v_r_597_);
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
else
{
lean_object* v___x_631_; 
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 4, v_l_5_);
lean_ctor_set(v___x_8_, 0, v___x_479_);
v___x_631_ = v___x_8_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v___x_479_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_k_3_);
lean_ctor_set(v_reuseFailAlloc_632_, 2, v_v_4_);
lean_ctor_set(v_reuseFailAlloc_632_, 3, v_l_5_);
lean_ctor_set(v_reuseFailAlloc_632_, 4, v_l_5_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
return v___x_631_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_t_2_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg___boxed(lean_object* v_k_635_, lean_object* v_t_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_k_635_, v_t_636_);
lean_dec(v_k_635_);
return v_res_637_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo___redArg(lean_object* v_name_638_, lean_object* v_a_639_){
_start:
{
lean_object* v___x_641_; lean_object* v_remaining_642_; uint8_t v___x_643_; 
v___x_641_ = lean_st_ref_get(v_a_639_);
v_remaining_642_ = lean_ctor_get(v___x_641_, 1);
lean_inc(v_remaining_642_);
lean_dec(v___x_641_);
v___x_643_ = l_Lean_NameSet_contains(v_remaining_642_, v_name_638_);
lean_dec(v_remaining_642_);
if (v___x_643_ == 0)
{
uint8_t v_tag_644_; lean_object* v___x_645_; 
lean_dec(v_name_638_);
v_tag_644_ = 0;
v___x_645_ = lean_box(v___x_643_);
struct lean_results_1 _res = {v___x_645_, v_tag_644_};
return _res;
}
else
{
lean_object* v___x_646_; lean_object* v_env_647_; lean_object* v_remaining_648_; lean_object* v_pending_649_; lean_object* v_postponedConstructors_650_; lean_object* v_postponedRecursors_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_663_; 
v___x_646_ = lean_st_ref_take(v_a_639_);
v_env_647_ = lean_ctor_get(v___x_646_, 0);
v_remaining_648_ = lean_ctor_get(v___x_646_, 1);
v_pending_649_ = lean_ctor_get(v___x_646_, 2);
v_postponedConstructors_650_ = lean_ctor_get(v___x_646_, 3);
v_postponedRecursors_651_ = lean_ctor_get(v___x_646_, 4);
v_isSharedCheck_663_ = !lean_is_exclusive(v___x_646_);
if (v_isSharedCheck_663_ == 0)
{
v___x_653_ = v___x_646_;
v_isShared_654_ = v_isSharedCheck_663_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_postponedRecursors_651_);
lean_inc(v_postponedConstructors_650_);
lean_inc(v_pending_649_);
lean_inc(v_remaining_648_);
lean_inc(v_env_647_);
lean_dec(v___x_646_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_663_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_658_; 
v___x_655_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_name_638_, v_remaining_648_);
v___x_656_ = l_Lean_NameSet_insert(v_pending_649_, v_name_638_);
if (v_isShared_654_ == 0)
{
lean_ctor_set(v___x_653_, 2, v___x_656_);
lean_ctor_set(v___x_653_, 1, v___x_655_);
v___x_658_ = v___x_653_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_env_647_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v___x_655_);
lean_ctor_set(v_reuseFailAlloc_662_, 2, v___x_656_);
lean_ctor_set(v_reuseFailAlloc_662_, 3, v_postponedConstructors_650_);
lean_ctor_set(v_reuseFailAlloc_662_, 4, v_postponedRecursors_651_);
v___x_658_ = v_reuseFailAlloc_662_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
lean_object* v___x_659_; uint8_t v_tag_660_; lean_object* v___x_661_; 
v___x_659_ = lean_st_ref_put(v_a_639_, v___x_658_);
v_tag_660_ = 0;
v___x_661_ = lean_box(v___x_643_);
struct lean_results_1 _res = {v___x_661_, v_tag_660_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo___redArg___boxed(lean_object* v_name_664_, lean_object* v_a_665_, lean_object* v_a_666_){
_start:
{
lean_object* v_res_667_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo___redArg(v_name_664_, v_a_665_);
v_res_667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_667_, 0, _res.v0);
}
lean_dec(v_a_665_);
return v_res_667_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo(lean_object* v_name_668_, lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
return l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo___redArg(v_name_668_, v_a_670_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo___boxed(lean_object* v_name_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_){
_start:
{
lean_object* v_res_678_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo(v_name_674_, v_a_675_, v_a_676_);
v_res_678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_678_, 0, _res.v0);
}
lean_dec(v_a_676_);
lean_dec_ref(v_a_675_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0(lean_object* v_00_u03b2_679_, lean_object* v_k_680_, lean_object* v_t_681_, lean_object* v_h_682_){
_start:
{
lean_object* v___x_683_; 
v___x_683_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_k_680_, v_t_681_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___boxed(lean_object* v_00_u03b2_684_, lean_object* v_k_685_, lean_object* v_t_686_, lean_object* v_h_687_){
_start:
{
lean_object* v_res_688_; 
v_res_688_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0(v_00_u03b2_684_, v_k_685_, v_t_686_, v_h_687_);
lean_dec(v_k_685_);
return v_res_688_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException___redArg(lean_object* v_ex_689_){
_start:
{
lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; uint8_t v_tag_695_; 
v___x_691_ = l_Lean_Options_empty;
v___x_692_ = l_Lean_Kernel_Exception_toMessageData(v_ex_689_, v___x_691_);
v___x_693_ = l_Lean_MessageData_toString(v___x_692_);
v___x_694_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
v_tag_695_ = 1;
struct lean_results_1 _res = {v___x_694_, v_tag_695_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException___redArg___boxed(lean_object* v_ex_696_, lean_object* v_a_697_){
_start:
{
lean_object* v_res_698_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException___redArg(v_ex_696_);
v_res_698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_698_, 0, _res.v0);
}
return v_res_698_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException(lean_object* v_ex_699_, lean_object* v_a_700_, lean_object* v_a_701_){
_start:
{
return l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException___redArg(v_ex_699_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException___boxed(lean_object* v_ex_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_){
_start:
{
lean_object* v_res_709_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException(v_ex_705_, v_a_706_, v_a_707_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
lean_dec(v_a_707_);
lean_dec_ref(v_a_706_);
return v_res_709_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(lean_object* v_d_710_, lean_object* v_a_711_){
_start:
{
lean_object* v___x_713_; lean_object* v_env_714_; size_t v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
v___x_713_ = lean_st_ref_get(v_a_711_);
v_env_714_ = lean_ctor_get(v___x_713_, 0);
lean_inc_ref(v_env_714_);
lean_dec(v___x_713_);
v___x_715_ = ((size_t)0ULL);
v___x_716_ = lean_box(0);
v___x_717_ = lean_add_decl(v_env_714_, v___x_715_, v___x_715_, v_d_710_, v___x_716_);
if (lean_ptr_tag(v___x_717_) == 0)
{
lean_object* v_a_718_; 
v_a_718_ = lean_ctor_get(v___x_717_, 0);
lean_inc(v_a_718_);
lean_dec_ref_known(v___x_717_, 1);
return l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_throwKernelException___redArg(v_a_718_);
}
else
{
lean_object* v_a_721_; lean_object* v___x_722_; lean_object* v_remaining_723_; lean_object* v_pending_724_; lean_object* v_postponedConstructors_725_; lean_object* v_postponedRecursors_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_736_; 
v_a_721_ = lean_ctor_get(v___x_717_, 0);
lean_inc(v_a_721_);
lean_dec_ref_known(v___x_717_, 1);
v___x_722_ = lean_st_ref_take(v_a_711_);
v_remaining_723_ = lean_ctor_get(v___x_722_, 1);
v_pending_724_ = lean_ctor_get(v___x_722_, 2);
v_postponedConstructors_725_ = lean_ctor_get(v___x_722_, 3);
v_postponedRecursors_726_ = lean_ctor_get(v___x_722_, 4);
v_isSharedCheck_736_ = !lean_is_exclusive(v___x_722_);
if (v_isSharedCheck_736_ == 0)
{
lean_object* v_unused_737_; 
v_unused_737_ = lean_ctor_get(v___x_722_, 0);
lean_dec(v_unused_737_);
v___x_728_ = v___x_722_;
v_isShared_729_ = v_isSharedCheck_736_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_postponedRecursors_726_);
lean_inc(v_postponedConstructors_725_);
lean_inc(v_pending_724_);
lean_inc(v_remaining_723_);
lean_dec(v___x_722_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_736_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v___x_732_; 
v___x_730_ = lean_box(0);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v_a_721_);
v___x_732_ = v___x_728_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v_a_721_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_remaining_723_);
lean_ctor_set(v_reuseFailAlloc_735_, 2, v_pending_724_);
lean_ctor_set(v_reuseFailAlloc_735_, 3, v_postponedConstructors_725_);
lean_ctor_set(v_reuseFailAlloc_735_, 4, v_postponedRecursors_726_);
v___x_732_ = v_reuseFailAlloc_735_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
lean_object* v___x_733_; uint8_t v_tag_734_; 
v___x_733_ = lean_st_ref_put(v_a_711_, v___x_732_);
v_tag_734_ = 0;
struct lean_results_1 _res = {v___x_730_, v_tag_734_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg___boxed(lean_object* v_d_738_, lean_object* v_a_739_, lean_object* v_a_740_){
_start:
{
lean_object* v_res_741_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(v_d_738_, v_a_739_);
v_res_741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_741_, 0, _res.v0);
}
lean_dec(v_a_739_);
lean_dec(v_d_738_);
return v_res_741_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl(lean_object* v_d_742_, lean_object* v_a_743_, lean_object* v_a_744_){
_start:
{
return l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(v_d_742_, v_a_744_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___boxed(lean_object* v_d_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
lean_object* v_res_752_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl(v_d_748_, v_a_749_, v_a_750_);
v_res_752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_752_, 0, _res.v0);
}
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec(v_d_748_);
return v_res_752_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__5(lean_object* v_x_753_, lean_object* v_x_754_){
_start:
{
if (!lean_is_scalar(v_x_753_))
{
if (!lean_is_scalar(v_x_754_))
{
lean_object* v_val_758_; lean_object* v_val_759_; uint8_t v___x_760_; 
v_val_758_ = lean_ctor_get(v_x_753_, 0);
v_val_759_ = lean_ctor_get(v_x_754_, 0);
v___x_760_ = l_Lean_instBEqConstantInfo_beq(v_val_758_, v_val_759_);
return v___x_760_;
}
else
{
uint8_t v___x_757_; 
v___x_757_ = 0;
return v___x_757_;
}
}
else
{
if (!lean_is_scalar(v_x_754_))
{
uint8_t v___x_756_; 
v___x_756_ = 0;
return v___x_756_;
}
else
{
uint8_t v___x_755_; 
v___x_755_ = 1;
return v___x_755_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__5___boxed(lean_object* v_x_761_, lean_object* v_x_762_){
_start:
{
uint8_t v_res_763_; lean_object* v_r_764_; 
v_res_763_ = l_instBEqOption_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__5(v_x_761_, v_x_762_);
lean_dec(v_x_762_);
lean_dec(v_x_761_);
v_r_764_ = lean_box(v_res_763_);
return v_r_764_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15___closed__0(void){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = l_instMonadEIO___redArg();
return v___x_765_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15(lean_object* v_msg_766_, lean_object* v___y_767_, lean_object* v___y_768_){
_start:
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___f_774_; lean_object* v___x_43218__overap_775_; lean_object* v___x_776_; 
v___x_770_ = lean_obj_once(&l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15___closed__0, &l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15___closed__0_once, _init_l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15___closed__0);
v___x_771_ = l_StateRefT_x27_instMonad___redArg(v___x_770_);
v___x_772_ = lean_box(0);
v___x_773_ = l_instInhabitedOfMonad___redArg(v___x_771_, v___x_772_);
v___f_774_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_774_, 0, v___x_773_);
v___x_43218__overap_775_ = lean_panic_fn_borrowed(v___f_774_, v_msg_766_);
lean_dec_ref(v___f_774_);
lean_inc(v___y_768_);
lean_inc_ref(v___y_767_);
v___x_776_ = lean_apply_3(v___x_43218__overap_775_, v___y_767_, v___y_768_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_776_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_776_);
lean_dec_ref(v___x_776_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15___boxed(lean_object* v_msg_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
lean_object* v_res_781_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15(v_msg_777_, v___y_778_, v___y_779_);
v_res_781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_781_, 0, _res.v0);
}
lean_dec(v___y_779_);
lean_dec_ref(v___y_778_);
return v_res_781_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(lean_object* v_name_784_, lean_object* v_____r_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
lean_object* v___x_789_; lean_object* v_env_790_; lean_object* v_remaining_791_; lean_object* v_pending_792_; lean_object* v_postponedConstructors_793_; lean_object* v_postponedRecursors_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_805_; 
v___x_789_ = lean_st_ref_take(v___y_787_);
v_env_790_ = lean_ctor_get(v___x_789_, 0);
v_remaining_791_ = lean_ctor_get(v___x_789_, 1);
v_pending_792_ = lean_ctor_get(v___x_789_, 2);
v_postponedConstructors_793_ = lean_ctor_get(v___x_789_, 3);
v_postponedRecursors_794_ = lean_ctor_get(v___x_789_, 4);
v_isSharedCheck_805_ = !lean_is_exclusive(v___x_789_);
if (v_isSharedCheck_805_ == 0)
{
v___x_796_ = v___x_789_;
v_isShared_797_ = v_isSharedCheck_805_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_postponedRecursors_794_);
lean_inc(v_postponedConstructors_793_);
lean_inc(v_pending_792_);
lean_inc(v_remaining_791_);
lean_inc(v_env_790_);
lean_dec(v___x_789_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_805_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___x_798_; lean_object* v___x_800_; 
v___x_798_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_name_784_, v_pending_792_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 2, v___x_798_);
v___x_800_ = v___x_796_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_env_790_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v_remaining_791_);
lean_ctor_set(v_reuseFailAlloc_804_, 2, v___x_798_);
lean_ctor_set(v_reuseFailAlloc_804_, 3, v_postponedConstructors_793_);
lean_ctor_set(v_reuseFailAlloc_804_, 4, v_postponedRecursors_794_);
v___x_800_ = v_reuseFailAlloc_804_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v_tag_803_; 
v___x_801_ = lean_st_ref_put(v___y_787_, v___x_800_);
v___x_802_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0___closed__0));
v_tag_803_ = 0;
struct lean_results_1 _res = {v___x_802_, v_tag_803_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0___boxed(lean_object* v_name_806_, lean_object* v_____r_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_){
_start:
{
lean_object* v_res_811_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(v_name_806_, v_____r_807_, v___y_808_, v___y_809_);
v_res_811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_811_, 0, _res.v0);
}
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
lean_dec(v_name_806_);
return v_res_811_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__1(lean_object* v_val_812_, lean_object* v___f_813_, lean_object* v_____r_814_, lean_object* v___y_815_, lean_object* v___y_816_){
_start:
{
lean_object* v___x_818_; lean_object* v___y_819_; uint8_t v___y_820_; 
v___x_818_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_818_, 0, v_val_812_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(v___x_818_, v___y_816_);
v___y_819_ = _res.v0;
v___y_820_ = _res.v1;
}
lean_dec_ref_known(v___x_818_, 1);
if (v___y_820_ == 0)
{
lean_object* v___x_821_; 
lean_inc(v___y_816_);
lean_inc_ref(v___y_815_);
v___x_821_ = lean_apply_4(v___f_813_, v___y_819_, v___y_815_, v___y_816_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_821_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_821_);
lean_dec_ref(v___x_821_);
return _res;
}
else
{
uint8_t v_tag_822_; 
lean_dec_ref(v___f_813_);
v_tag_822_ = 1;
struct lean_results_1 _res = {v___y_819_, v_tag_822_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__1___boxed(lean_object* v_val_823_, lean_object* v___f_824_, lean_object* v_____r_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v_res_829_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__1(v_val_823_, v___f_824_, v_____r_825_, v___y_826_, v___y_827_);
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
return v_res_829_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__2(lean_object* v___f_830_, lean_object* v_x_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_835_ = lean_box(0);
lean_inc(v___y_833_);
lean_inc_ref(v___y_832_);
v___x_836_ = lean_apply_4(v___f_830_, v___x_835_, v___y_832_, v___y_833_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_836_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_836_);
lean_dec_ref(v___x_836_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__2___boxed(lean_object* v___f_837_, lean_object* v_x_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
lean_object* v_res_842_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__2(v___f_837_, v_x_838_, v___y_839_, v___y_840_);
v_res_842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_842_, 0, _res.v0);
}
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
lean_dec(v_x_838_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1___redArg(lean_object* v_a_843_, lean_object* v_x_844_){
_start:
{
if (!lean_is_scalar(v_x_844_))
{
lean_object* v_key_846_; lean_object* v_value_847_; lean_object* v_tail_848_; uint8_t v___x_849_; 
v_key_846_ = lean_ctor_get(v_x_844_, 0);
v_value_847_ = lean_ctor_get(v_x_844_, 1);
v_tail_848_ = lean_ctor_get(v_x_844_, 2);
v___x_849_ = lean_name_eq(v_key_846_, v_a_843_);
if (v___x_849_ == 0)
{
v_x_844_ = v_tail_848_;
goto _start;
}
else
{
lean_object* v___x_851_; 
lean_inc(v_value_847_);
v___x_851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_851_, 0, v_value_847_);
return v___x_851_;
}
}
else
{
lean_object* v___x_845_; 
v___x_845_ = lean_box(0);
return v___x_845_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1___redArg___boxed(lean_object* v_a_852_, lean_object* v_x_853_){
_start:
{
lean_object* v_res_854_; 
v_res_854_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1___redArg(v_a_852_, v_x_853_);
lean_dec(v_x_853_);
lean_dec(v_a_852_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(lean_object* v_m_855_, lean_object* v_a_856_){
_start:
{
lean_object* v_buckets_857_; lean_object* v___x_858_; uint64_t v___y_860_; 
v_buckets_857_ = lean_ctor_get(v_m_855_, 1);
v___x_858_ = lean_array_get_size(v_buckets_857_);
if (lean_obj_tag(v_a_856_) == 0)
{
uint64_t v___x_874_; 
v___x_874_ = 1723ULL;
v___y_860_ = v___x_874_;
goto v___jp_859_;
}
else
{
uint64_t v_hash_875_; 
v_hash_875_ = lean_ctor_get_uint64(v_a_856_, sizeof(void*)*2);
v___y_860_ = v_hash_875_;
goto v___jp_859_;
}
v___jp_859_:
{
uint64_t v___x_861_; uint64_t v___x_862_; uint64_t v_fold_863_; uint64_t v___x_864_; uint64_t v___x_865_; uint64_t v___x_866_; size_t v___x_867_; size_t v___x_868_; size_t v___x_869_; size_t v___x_870_; size_t v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_861_ = 32ULL;
v___x_862_ = lean_uint64_shift_right(v___y_860_, v___x_861_);
v_fold_863_ = lean_uint64_xor(v___y_860_, v___x_862_);
v___x_864_ = 16ULL;
v___x_865_ = lean_uint64_shift_right(v_fold_863_, v___x_864_);
v___x_866_ = lean_uint64_xor(v_fold_863_, v___x_865_);
v___x_867_ = lean_uint64_to_usize(v___x_866_);
v___x_868_ = lean_usize_of_nat(v___x_858_);
v___x_869_ = ((size_t)1ULL);
v___x_870_ = lean_usize_sub(v___x_868_, v___x_869_);
v___x_871_ = lean_usize_land(v___x_867_, v___x_870_);
v___x_872_ = lean_array_uget_borrowed(v_buckets_857_, v___x_871_);
v___x_873_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1___redArg(v_a_856_, v___x_872_);
return v___x_873_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg___boxed(lean_object* v_m_876_, lean_object* v_a_877_){
_start:
{
lean_object* v_res_878_; 
v_res_878_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(v_m_876_, v_a_877_);
lean_dec(v_a_877_);
lean_dec_ref(v_m_876_);
return v_res_878_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg(uint8_t v___x_880_, lean_object* v_as_x27_881_, lean_object* v_b_882_, lean_object* v___y_883_, lean_object* v___y_884_){
_start:
{
if (!lean_is_scalar(v_as_x27_881_))
{
lean_object* v_head_887_; lean_object* v_tail_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
v_head_887_ = lean_ctor_get(v_as_x27_881_, 0);
v_tail_888_ = lean_ctor_get(v_as_x27_881_, 1);
v___x_889_ = lean_box(0);
v___x_890_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(v___y_883_, v_head_887_);
if (lean_obj_tag(v___x_890_) == 1)
{
lean_object* v___x_891_; lean_object* v_env_892_; lean_object* v___x_893_; uint8_t v___x_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_907_; 
v___x_891_ = lean_st_ref_get(v___y_884_);
v_env_892_ = lean_ctor_get(v___x_891_, 0);
lean_inc_ref(v_env_892_);
lean_dec(v___x_891_);
v___x_893_ = lean_environment_find(v_env_892_, v_head_887_);
lean_dec_ref(v_env_892_);
v___x_894_ = l_instBEqOption_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__5(v___x_893_, v___x_890_);
lean_dec(v___x_893_);
v_isSharedCheck_907_ = !lean_is_exclusive(v___x_890_);
if (v_isSharedCheck_907_ == 0)
{
lean_object* v_unused_908_; 
v_unused_908_ = lean_ctor_get(v___x_890_, 0);
lean_dec(v_unused_908_);
v___x_896_ = v___x_890_;
v_isShared_897_ = v_isSharedCheck_907_;
goto v_resetjp_895_;
}
else
{
lean_dec(v___x_890_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_907_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
if (v___x_894_ == 0)
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_902_; 
v___x_898_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg___closed__0));
lean_inc(v_head_887_);
v___x_899_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_head_887_, v___x_880_);
v___x_900_ = lean_string_append(v___x_898_, v___x_899_);
lean_dec_ref(v___x_899_);
if (v_isShared_897_ == 0)
{
lean_ctor_set_tag(v___x_896_, 18);
lean_ctor_set(v___x_896_, 0, v___x_900_);
v___x_902_ = v___x_896_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_900_);
v___x_902_ = v_reuseFailAlloc_904_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
uint8_t v_tag_903_; 
v_tag_903_ = 1;
struct lean_results_1 _res = {v___x_902_, v_tag_903_};
return _res;
}
}
else
{
lean_del_object(v___x_896_);
v_as_x27_881_ = v_tail_888_;
v_b_882_ = v___x_889_;
goto _start;
}
}
}
else
{
lean_dec(v___x_890_);
v_as_x27_881_ = v_tail_888_;
v_b_882_ = v___x_889_;
goto _start;
}
}
else
{
uint8_t v_tag_886_; 
v_tag_886_ = 0;
struct lean_results_1 _res = {v_b_882_, v_tag_886_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg___boxed(lean_object* v___x_911_, lean_object* v_as_x27_912_, lean_object* v_b_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
uint8_t v___x_44300__boxed_917_; lean_object* v_res_918_; 
v___x_44300__boxed_917_ = lean_unbox(v___x_911_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg(v___x_44300__boxed_917_, v_as_x27_912_, v_b_913_, v___y_914_, v___y_915_);
v_res_918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_918_, 0, _res.v0);
}
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec(v_as_x27_912_);
return v_res_918_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg(uint8_t v___x_920_, lean_object* v_as_x27_921_, lean_object* v_b_922_, lean_object* v___y_923_){
_start:
{
if (!lean_is_scalar(v_as_x27_921_))
{
lean_object* v_head_926_; lean_object* v_tail_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v_toConstantVal_930_; lean_object* v_env_931_; lean_object* v_name_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; uint8_t v___x_936_; 
v_head_926_ = lean_ctor_get(v_as_x27_921_, 0);
v_tail_927_ = lean_ctor_get(v_as_x27_921_, 1);
v___x_928_ = lean_box(0);
v___x_929_ = lean_st_ref_get(v___y_923_);
v_toConstantVal_930_ = lean_ctor_get(v_head_926_, 0);
v_env_931_ = lean_ctor_get(v___x_929_, 0);
lean_inc_ref(v_env_931_);
lean_dec(v___x_929_);
v_name_932_ = lean_ctor_get(v_toConstantVal_930_, 0);
v___x_933_ = lean_environment_find(v_env_931_, v_name_932_);
lean_dec_ref(v_env_931_);
lean_inc(v_head_926_);
v___x_934_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_934_, 0, v_head_926_);
v___x_935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
v___x_936_ = l_instBEqOption_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__5(v___x_933_, v___x_935_);
lean_dec_ref_known(v___x_935_, 1);
lean_dec(v___x_933_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v_tag_941_; 
v___x_937_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg___closed__0));
lean_inc(v_name_932_);
v___x_938_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_932_, v___x_920_);
v___x_939_ = lean_string_append(v___x_937_, v___x_938_);
lean_dec_ref(v___x_938_);
v___x_940_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
v_tag_941_ = 1;
struct lean_results_1 _res = {v___x_940_, v_tag_941_};
return _res;
}
else
{
v_as_x27_921_ = v_tail_927_;
v_b_922_ = v___x_928_;
goto _start;
}
}
else
{
uint8_t v_tag_925_; 
v_tag_925_ = 0;
struct lean_results_1 _res = {v_b_922_, v_tag_925_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg___boxed(lean_object* v___x_944_, lean_object* v_as_x27_945_, lean_object* v_b_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
uint8_t v___x_44368__boxed_949_; lean_object* v_res_950_; 
v___x_44368__boxed_949_ = lean_unbox(v___x_944_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg(v___x_44368__boxed_949_, v_as_x27_945_, v_b_946_, v___y_947_);
v_res_950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_950_, 0, _res.v0);
}
lean_dec(v___y_947_);
lean_dec(v_as_x27_945_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__0(lean_object* v_a_951_, lean_object* v_a_952_){
_start:
{
if (!lean_is_scalar(v_a_951_))
{
lean_object* v_head_954_; lean_object* v_tail_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_966_; 
v_head_954_ = lean_ctor_get(v_a_951_, 0);
v_tail_955_ = lean_ctor_get(v_a_951_, 1);
v_isSharedCheck_966_ = !lean_is_exclusive(v_a_951_);
if (v_isSharedCheck_966_ == 0)
{
v___x_957_ = v_a_951_;
v_isShared_958_ = v_isSharedCheck_966_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_tail_955_);
lean_inc(v_head_954_);
lean_dec(v_a_951_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_966_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_963_; 
v___x_959_ = l_Lean_ConstantInfo_name(v_head_954_);
v___x_960_ = l_Lean_ConstantInfo_type(v_head_954_);
lean_dec(v_head_954_);
v___x_961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_961_, 0, v___x_959_);
lean_ctor_set(v___x_961_, 1, v___x_960_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 1, v_a_952_);
lean_ctor_set(v___x_957_, 0, v___x_961_);
v___x_963_ = v___x_957_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v___x_961_);
lean_ctor_set(v_reuseFailAlloc_965_, 1, v_a_952_);
v___x_963_ = v_reuseFailAlloc_965_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
v_a_951_ = v_tail_955_;
v_a_952_ = v___x_963_;
goto _start;
}
}
}
else
{
lean_object* v___x_953_; 
v___x_953_ = l_List_reverse___redArg(v_a_952_);
return v___x_953_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__13(lean_object* v_a_967_, lean_object* v_a_968_){
_start:
{
if (!lean_is_scalar(v_a_967_))
{
lean_object* v_head_970_; lean_object* v_fst_971_; lean_object* v_toConstantVal_972_; lean_object* v_tail_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_992_; 
v_head_970_ = lean_ctor_get(v_a_967_, 0);
lean_inc(v_head_970_);
v_fst_971_ = lean_ctor_get(v_head_970_, 0);
lean_inc(v_fst_971_);
v_toConstantVal_972_ = lean_ctor_get(v_fst_971_, 0);
lean_inc_ref(v_toConstantVal_972_);
v_tail_973_ = lean_ctor_get(v_a_967_, 1);
v_isSharedCheck_992_ = !lean_is_exclusive(v_a_967_);
if (v_isSharedCheck_992_ == 0)
{
lean_object* v_unused_993_; 
v_unused_993_ = lean_ctor_get(v_a_967_, 0);
lean_dec(v_unused_993_);
v___x_975_ = v_a_967_;
v_isShared_976_ = v_isSharedCheck_992_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_tail_973_);
lean_dec(v_a_967_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_992_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v_snd_977_; uint8_t v_isImpredicative_978_; uint8_t v_isK_979_; uint8_t v_hasProjections_980_; uint8_t v_hasEta_981_; uint8_t v_hasLargeElim_982_; lean_object* v_name_983_; lean_object* v_type_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_989_; 
v_snd_977_ = lean_ctor_get(v_head_970_, 1);
lean_inc(v_snd_977_);
lean_dec(v_head_970_);
v_isImpredicative_978_ = lean_ctor_get_uint8(v_fst_971_, sizeof(void*)*6 + 2);
v_isK_979_ = lean_ctor_get_uint8(v_fst_971_, sizeof(void*)*6 + 3);
v_hasProjections_980_ = lean_ctor_get_uint8(v_fst_971_, sizeof(void*)*6 + 4);
v_hasEta_981_ = lean_ctor_get_uint8(v_fst_971_, sizeof(void*)*6 + 5);
v_hasLargeElim_982_ = lean_ctor_get_uint8(v_fst_971_, sizeof(void*)*6 + 6);
lean_dec(v_fst_971_);
v_name_983_ = lean_ctor_get(v_toConstantVal_972_, 0);
lean_inc(v_name_983_);
v_type_984_ = lean_ctor_get(v_toConstantVal_972_, 2);
lean_inc_ref(v_type_984_);
lean_dec_ref(v_toConstantVal_972_);
v___x_985_ = lean_box(0);
v___x_986_ = l_List_mapTR_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__0(v_snd_977_, v___x_985_);
v___x_987_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_987_, 0, v_name_983_);
lean_ctor_set(v___x_987_, 1, v_type_984_);
lean_ctor_set(v___x_987_, 2, v___x_986_);
lean_ctor_set_uint8(v___x_987_, sizeof(void*)*3, v_isImpredicative_978_);
lean_ctor_set_uint8(v___x_987_, sizeof(void*)*3 + 1, v_isK_979_);
lean_ctor_set_uint8(v___x_987_, sizeof(void*)*3 + 2, v_hasProjections_980_);
lean_ctor_set_uint8(v___x_987_, sizeof(void*)*3 + 3, v_hasEta_981_);
lean_ctor_set_uint8(v___x_987_, sizeof(void*)*3 + 4, v_hasLargeElim_982_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 1, v_a_968_);
lean_ctor_set(v___x_975_, 0, v___x_987_);
v___x_989_ = v___x_975_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_991_, 1, v_a_968_);
v___x_989_ = v_reuseFailAlloc_991_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
v_a_967_ = v_tail_973_;
v_a_968_ = v___x_989_;
goto _start;
}
}
}
else
{
lean_object* v___x_969_; 
v___x_969_ = l_List_reverse___redArg(v_a_968_);
return v___x_969_;
}
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__4(lean_object* v_a_994_, lean_object* v_x_995_){
_start:
{
if (!lean_is_scalar(v_x_995_))
{
lean_object* v_head_997_; lean_object* v_tail_998_; uint8_t v___x_999_; 
v_head_997_ = lean_ctor_get(v_x_995_, 0);
v_tail_998_ = lean_ctor_get(v_x_995_, 1);
v___x_999_ = lean_name_eq(v_a_994_, v_head_997_);
if (v___x_999_ == 0)
{
v_x_995_ = v_tail_998_;
goto _start;
}
else
{
return v___x_999_;
}
}
else
{
uint8_t v___x_996_; 
v___x_996_ = 0;
return v___x_996_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__4___boxed(lean_object* v_a_1001_, lean_object* v_x_1002_){
_start:
{
uint8_t v_res_1003_; lean_object* v_r_1004_; 
v_res_1003_ = l_List_elem___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__4(v_a_1001_, v_x_1002_);
lean_dec(v_x_1002_);
lean_dec(v_a_1001_);
v_r_1004_ = lean_box(v_res_1003_);
return v_r_1004_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10___redArg(lean_object* v_as_x27_1005_, lean_object* v_b_1006_, lean_object* v___y_1007_){
_start:
{
if (!lean_is_scalar(v_as_x27_1005_))
{
lean_object* v_head_1010_; lean_object* v_tail_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v_toConstantVal_1014_; lean_object* v_env_1015_; lean_object* v_remaining_1016_; lean_object* v_pending_1017_; lean_object* v_postponedConstructors_1018_; lean_object* v_postponedRecursors_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1032_; 
v_head_1010_ = lean_ctor_get(v_as_x27_1005_, 0);
v_tail_1011_ = lean_ctor_get(v_as_x27_1005_, 1);
v___x_1012_ = lean_box(0);
v___x_1013_ = lean_st_ref_take(v___y_1007_);
v_toConstantVal_1014_ = lean_ctor_get(v_head_1010_, 0);
v_env_1015_ = lean_ctor_get(v___x_1013_, 0);
v_remaining_1016_ = lean_ctor_get(v___x_1013_, 1);
v_pending_1017_ = lean_ctor_get(v___x_1013_, 2);
v_postponedConstructors_1018_ = lean_ctor_get(v___x_1013_, 3);
v_postponedRecursors_1019_ = lean_ctor_get(v___x_1013_, 4);
v_isSharedCheck_1032_ = !lean_is_exclusive(v___x_1013_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1021_ = v___x_1013_;
v_isShared_1022_ = v_isSharedCheck_1032_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_postponedRecursors_1019_);
lean_inc(v_postponedConstructors_1018_);
lean_inc(v_pending_1017_);
lean_inc(v_remaining_1016_);
lean_inc(v_env_1015_);
lean_dec(v___x_1013_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1032_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v_name_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1027_; 
v_name_1023_ = lean_ctor_get(v_toConstantVal_1014_, 0);
v___x_1024_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_name_1023_, v_remaining_1016_);
v___x_1025_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_name_1023_, v_pending_1017_);
if (v_isShared_1022_ == 0)
{
lean_ctor_set(v___x_1021_, 2, v___x_1025_);
lean_ctor_set(v___x_1021_, 1, v___x_1024_);
v___x_1027_ = v___x_1021_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_env_1015_);
lean_ctor_set(v_reuseFailAlloc_1031_, 1, v___x_1024_);
lean_ctor_set(v_reuseFailAlloc_1031_, 2, v___x_1025_);
lean_ctor_set(v_reuseFailAlloc_1031_, 3, v_postponedConstructors_1018_);
lean_ctor_set(v_reuseFailAlloc_1031_, 4, v_postponedRecursors_1019_);
v___x_1027_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
lean_object* v___x_1028_; 
v___x_1028_ = lean_st_ref_put(v___y_1007_, v___x_1027_);
v_as_x27_1005_ = v_tail_1011_;
v_b_1006_ = v___x_1012_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1009_; 
v_tag_1009_ = 0;
struct lean_results_1 _res = {v_b_1006_, v_tag_1009_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10___redArg___boxed(lean_object* v_as_x27_1033_, lean_object* v_b_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
lean_object* v_res_1037_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10___redArg(v_as_x27_1033_, v_b_1034_, v___y_1035_);
v_res_1037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1037_, 0, _res.v0);
}
lean_dec(v___y_1035_);
lean_dec(v_as_x27_1033_);
return v_res_1037_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6___redArg(lean_object* v_as_x27_1038_, lean_object* v_b_1039_, lean_object* v___y_1040_){
_start:
{
if (!lean_is_scalar(v_as_x27_1038_))
{
lean_object* v_head_1043_; lean_object* v_tail_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v_env_1047_; lean_object* v_remaining_1048_; lean_object* v_pending_1049_; lean_object* v_postponedConstructors_1050_; lean_object* v_postponedRecursors_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1063_; 
v_head_1043_ = lean_ctor_get(v_as_x27_1038_, 0);
v_tail_1044_ = lean_ctor_get(v_as_x27_1038_, 1);
v___x_1045_ = lean_box(0);
v___x_1046_ = lean_st_ref_take(v___y_1040_);
v_env_1047_ = lean_ctor_get(v___x_1046_, 0);
v_remaining_1048_ = lean_ctor_get(v___x_1046_, 1);
v_pending_1049_ = lean_ctor_get(v___x_1046_, 2);
v_postponedConstructors_1050_ = lean_ctor_get(v___x_1046_, 3);
v_postponedRecursors_1051_ = lean_ctor_get(v___x_1046_, 4);
v_isSharedCheck_1063_ = !lean_is_exclusive(v___x_1046_);
if (v_isSharedCheck_1063_ == 0)
{
v___x_1053_ = v___x_1046_;
v_isShared_1054_ = v_isSharedCheck_1063_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_postponedRecursors_1051_);
lean_inc(v_postponedConstructors_1050_);
lean_inc(v_pending_1049_);
lean_inc(v_remaining_1048_);
lean_inc(v_env_1047_);
lean_dec(v___x_1046_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1063_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1058_; 
v___x_1055_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_head_1043_, v_remaining_1048_);
v___x_1056_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo_spec__0___redArg(v_head_1043_, v_pending_1049_);
if (v_isShared_1054_ == 0)
{
lean_ctor_set(v___x_1053_, 2, v___x_1056_);
lean_ctor_set(v___x_1053_, 1, v___x_1055_);
v___x_1058_ = v___x_1053_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_env_1047_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v___x_1055_);
lean_ctor_set(v_reuseFailAlloc_1062_, 2, v___x_1056_);
lean_ctor_set(v_reuseFailAlloc_1062_, 3, v_postponedConstructors_1050_);
lean_ctor_set(v_reuseFailAlloc_1062_, 4, v_postponedRecursors_1051_);
v___x_1058_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
lean_object* v___x_1059_; 
v___x_1059_ = lean_st_ref_put(v___y_1040_, v___x_1058_);
v_as_x27_1038_ = v_tail_1044_;
v_b_1039_ = v___x_1045_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1042_; 
v_tag_1042_ = 0;
struct lean_results_1 _res = {v_b_1039_, v_tag_1042_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6___redArg___boxed(lean_object* v_as_x27_1064_, lean_object* v_b_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v_res_1068_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6___redArg(v_as_x27_1064_, v_b_1065_, v___y_1066_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec(v___y_1066_);
lean_dec(v_as_x27_1064_);
return v_res_1068_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg(uint8_t v___x_1072_, lean_object* v_name_1073_, lean_object* v_x_1074_, lean_object* v_x_1075_, lean_object* v___y_1076_){
_start:
{
if (!lean_is_scalar(v_x_1074_))
{
lean_object* v_head_1080_; lean_object* v_tail_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1105_; 
v_head_1080_ = lean_ctor_get(v_x_1074_, 0);
v_tail_1081_ = lean_ctor_get(v_x_1074_, 1);
v_isSharedCheck_1105_ = !lean_is_exclusive(v_x_1074_);
if (v_isSharedCheck_1105_ == 0)
{
v___x_1083_ = v_x_1074_;
v_isShared_1084_ = v_isSharedCheck_1105_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_tail_1081_);
lean_inc(v_head_1080_);
lean_dec(v_x_1074_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1105_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1097_; 
v___x_1097_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(v___y_1076_, v_head_1080_);
if (lean_obj_tag(v___x_1097_) == 1)
{
lean_object* v_val_1098_; 
v_val_1098_ = lean_ctor_get(v___x_1097_, 0);
lean_inc(v_val_1098_);
lean_dec_ref_known(v___x_1097_, 1);
if (lean_obj_tag(v_val_1098_) == 5)
{
lean_object* v_val_1099_; lean_object* v___x_1101_; 
lean_dec(v_head_1080_);
v_val_1099_ = lean_ctor_get(v_val_1098_, 0);
lean_inc_ref(v_val_1099_);
lean_dec_ref_known(v_val_1098_, 1);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 1, v_x_1075_);
lean_ctor_set(v___x_1083_, 0, v_val_1099_);
v___x_1101_ = v___x_1083_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v_val_1099_);
lean_ctor_set(v_reuseFailAlloc_1104_, 1, v_x_1075_);
v___x_1101_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
v_x_1074_ = v_tail_1081_;
v_x_1075_ = v___x_1101_;
goto _start;
}
}
else
{
lean_dec(v_val_1098_);
lean_del_object(v___x_1083_);
lean_dec(v_tail_1081_);
lean_dec(v_x_1075_);
goto v___jp_1085_;
}
}
else
{
lean_dec(v___x_1097_);
lean_del_object(v___x_1083_);
lean_dec(v_tail_1081_);
lean_dec(v_x_1075_);
goto v___jp_1085_;
}
v___jp_1085_:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; uint8_t v_tag_1096_; 
v___x_1086_ = ((lean_object*)(l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__0));
v___x_1087_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_head_1080_, v___x_1072_);
v___x_1088_ = lean_string_append(v___x_1086_, v___x_1087_);
lean_dec_ref(v___x_1087_);
v___x_1089_ = ((lean_object*)(l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__1));
v___x_1090_ = lean_string_append(v___x_1088_, v___x_1089_);
v___x_1091_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1073_, v___x_1072_);
v___x_1092_ = lean_string_append(v___x_1090_, v___x_1091_);
lean_dec_ref(v___x_1091_);
v___x_1093_ = ((lean_object*)(l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__2));
v___x_1094_ = lean_string_append(v___x_1092_, v___x_1093_);
v___x_1095_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1094_);
v_tag_1096_ = 1;
struct lean_results_1 _res = {v___x_1095_, v_tag_1096_};
return _res;
}
}
}
else
{
lean_object* v___x_1078_; uint8_t v_tag_1079_; 
lean_dec(v_name_1073_);
v___x_1078_ = l_List_reverse___redArg(v_x_1075_);
v_tag_1079_ = 0;
struct lean_results_1 _res = {v___x_1078_, v_tag_1079_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___boxed(lean_object* v___x_1106_, lean_object* v_name_1107_, lean_object* v_x_1108_, lean_object* v_x_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
uint8_t v___x_44589__boxed_1112_; lean_object* v_res_1113_; 
v___x_44589__boxed_1112_ = lean_unbox(v___x_1106_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg(v___x_44589__boxed_1112_, v_name_1107_, v_x_1108_, v_x_1109_, v___y_1110_);
v_res_1113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1113_, 0, _res.v0);
}
lean_dec_ref(v___y_1110_);
return v_res_1113_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__3(lean_object* v_x_1114_, lean_object* v_x_1115_){
_start:
{
if (!lean_is_scalar(v_x_1114_))
{
if (!lean_is_scalar(v_x_1115_))
{
lean_object* v_head_1119_; lean_object* v_tail_1120_; lean_object* v_head_1121_; lean_object* v_tail_1122_; uint8_t v___x_1123_; 
v_head_1119_ = lean_ctor_get(v_x_1114_, 0);
v_tail_1120_ = lean_ctor_get(v_x_1114_, 1);
v_head_1121_ = lean_ctor_get(v_x_1115_, 0);
v_tail_1122_ = lean_ctor_get(v_x_1115_, 1);
v___x_1123_ = lean_name_eq(v_head_1119_, v_head_1121_);
if (v___x_1123_ == 0)
{
return v___x_1123_;
}
else
{
v_x_1114_ = v_tail_1120_;
v_x_1115_ = v_tail_1122_;
goto _start;
}
}
else
{
uint8_t v___x_1118_; 
v___x_1118_ = 0;
return v___x_1118_;
}
}
else
{
if (!lean_is_scalar(v_x_1115_))
{
uint8_t v___x_1117_; 
v___x_1117_ = 0;
return v___x_1117_;
}
else
{
uint8_t v___x_1116_; 
v___x_1116_ = 1;
return v___x_1116_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__3___boxed(lean_object* v_x_1125_, lean_object* v_x_1126_){
_start:
{
uint8_t v_res_1127_; lean_object* v_r_1128_; 
v_res_1127_ = l_List_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__3(v_x_1125_, v_x_1126_);
lean_dec(v_x_1126_);
lean_dec(v_x_1125_);
v_r_1128_ = lean_box(v_res_1127_);
return v_r_1128_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg(uint8_t v___x_1131_, lean_object* v_val_1132_, lean_object* v_x_1133_, lean_object* v_x_1134_, lean_object* v___y_1135_){
_start:
{
if (!lean_is_scalar(v_x_1133_))
{
lean_object* v_head_1139_; lean_object* v_tail_1140_; lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1165_; 
v_head_1139_ = lean_ctor_get(v_x_1133_, 0);
v_tail_1140_ = lean_ctor_get(v_x_1133_, 1);
v_isSharedCheck_1165_ = !lean_is_exclusive(v_x_1133_);
if (v_isSharedCheck_1165_ == 0)
{
v___x_1142_ = v_x_1133_;
v_isShared_1143_ = v_isSharedCheck_1165_;
goto v_resetjp_1141_;
}
else
{
lean_inc(v_tail_1140_);
lean_inc(v_head_1139_);
lean_dec(v_x_1133_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1165_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v___x_1158_; 
v___x_1158_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(v___y_1135_, v_head_1139_);
if (lean_obj_tag(v___x_1158_) == 1)
{
lean_object* v_val_1159_; 
v_val_1159_ = lean_ctor_get(v___x_1158_, 0);
lean_inc(v_val_1159_);
lean_dec_ref_known(v___x_1158_, 1);
if (lean_obj_tag(v_val_1159_) == 6)
{
lean_object* v___x_1161_; 
lean_dec(v_head_1139_);
if (v_isShared_1143_ == 0)
{
lean_ctor_set(v___x_1142_, 1, v_x_1134_);
lean_ctor_set(v___x_1142_, 0, v_val_1159_);
v___x_1161_ = v___x_1142_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v_val_1159_);
lean_ctor_set(v_reuseFailAlloc_1164_, 1, v_x_1134_);
v___x_1161_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
v_x_1133_ = v_tail_1140_;
v_x_1134_ = v___x_1161_;
goto _start;
}
}
else
{
lean_dec(v_val_1159_);
lean_del_object(v___x_1142_);
lean_dec(v_tail_1140_);
lean_dec(v_x_1134_);
goto v___jp_1144_;
}
}
else
{
lean_dec(v___x_1158_);
lean_del_object(v___x_1142_);
lean_dec(v_tail_1140_);
lean_dec(v_x_1134_);
goto v___jp_1144_;
}
v___jp_1144_:
{
lean_object* v_toConstantVal_1145_; lean_object* v_name_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; uint8_t v_tag_1157_; 
v_toConstantVal_1145_ = lean_ctor_get(v_val_1132_, 0);
lean_inc_ref(v_toConstantVal_1145_);
lean_dec_ref(v_val_1132_);
v_name_1146_ = lean_ctor_get(v_toConstantVal_1145_, 0);
lean_inc(v_name_1146_);
lean_dec_ref(v_toConstantVal_1145_);
v___x_1147_ = ((lean_object*)(l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__0));
v___x_1148_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_head_1139_, v___x_1131_);
v___x_1149_ = lean_string_append(v___x_1147_, v___x_1148_);
lean_dec_ref(v___x_1148_);
v___x_1150_ = ((lean_object*)(l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___closed__0));
v___x_1151_ = lean_string_append(v___x_1149_, v___x_1150_);
v___x_1152_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1146_, v___x_1131_);
v___x_1153_ = lean_string_append(v___x_1151_, v___x_1152_);
lean_dec_ref(v___x_1152_);
v___x_1154_ = ((lean_object*)(l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___closed__1));
v___x_1155_ = lean_string_append(v___x_1153_, v___x_1154_);
v___x_1156_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
v_tag_1157_ = 1;
struct lean_results_1 _res = {v___x_1156_, v_tag_1157_};
return _res;
}
}
}
else
{
lean_object* v___x_1137_; uint8_t v_tag_1138_; 
lean_dec_ref(v_val_1132_);
v___x_1137_ = l_List_reverse___redArg(v_x_1134_);
v_tag_1138_ = 0;
struct lean_results_1 _res = {v___x_1137_, v_tag_1138_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg___boxed(lean_object* v___x_1166_, lean_object* v_val_1167_, lean_object* v_x_1168_, lean_object* v_x_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
uint8_t v___x_44698__boxed_1172_; lean_object* v_res_1173_; 
v___x_44698__boxed_1172_ = lean_unbox(v___x_1166_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg(v___x_44698__boxed_1172_, v_val_1167_, v_x_1168_, v_x_1169_, v___y_1170_);
v_res_1173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1173_, 0, _res.v0);
}
lean_dec_ref(v___y_1170_);
return v_res_1173_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__11(uint8_t v___x_1174_, lean_object* v_x_1175_, lean_object* v_x_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
if (!lean_is_scalar(v_x_1175_))
{
lean_object* v_head_1182_; lean_object* v_tail_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1198_; 
v_head_1182_ = lean_ctor_get(v_x_1175_, 0);
v_tail_1183_ = lean_ctor_get(v_x_1175_, 1);
v_isSharedCheck_1198_ = !lean_is_exclusive(v_x_1175_);
if (v_isSharedCheck_1198_ == 0)
{
v___x_1185_ = v_x_1175_;
v_isShared_1186_ = v_isSharedCheck_1198_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_tail_1183_);
lean_inc(v_head_1182_);
lean_dec(v_x_1175_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1198_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v_ctors_1187_; lean_object* v___x_1188_; lean_object* v___y_1189_; uint8_t v___y_1190_; 
v_ctors_1187_ = lean_ctor_get(v_head_1182_, 4);
v___x_1188_ = lean_box(0);
lean_inc(v_ctors_1187_);
lean_inc(v_head_1182_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg(v___x_1174_, v_head_1182_, v_ctors_1187_, v___x_1188_, v___y_1177_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
if (v___y_1190_ == 0)
{
lean_object* v___x_1191_; lean_object* v___x_1193_; 
v___x_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1191_, 0, v_head_1182_);
lean_ctor_set(v___x_1191_, 1, v___y_1189_);
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 1, v_x_1176_);
lean_ctor_set(v___x_1185_, 0, v___x_1191_);
v___x_1193_ = v___x_1185_;
goto v_reusejp_1192_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v___x_1191_);
lean_ctor_set(v_reuseFailAlloc_1196_, 1, v_x_1176_);
v___x_1193_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1192_;
}
v_reusejp_1192_:
{
v_x_1175_ = v_tail_1183_;
v_x_1176_ = v___x_1193_;
goto _start;
}
}
else
{
uint8_t v_tag_1197_; 
lean_del_object(v___x_1185_);
lean_dec(v_tail_1183_);
lean_dec(v_head_1182_);
lean_dec(v_x_1176_);
v_tag_1197_ = 1;
struct lean_results_1 _res = {v___y_1189_, v_tag_1197_};
return _res;
}
}
}
else
{
lean_object* v___x_1180_; uint8_t v_tag_1181_; 
v___x_1180_ = l_List_reverse___redArg(v_x_1176_);
v_tag_1181_ = 0;
struct lean_results_1 _res = {v___x_1180_, v_tag_1181_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__11___boxed(lean_object* v___x_1199_, lean_object* v_x_1200_, lean_object* v_x_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
uint8_t v___x_44776__boxed_1205_; lean_object* v_res_1206_; 
v___x_44776__boxed_1205_ = lean_unbox(v___x_1199_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__11(v___x_44776__boxed_1205_, v_x_1200_, v_x_1201_, v___y_1202_, v___y_1203_);
v_res_1206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1206_, 0, _res.v0);
}
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
return v_res_1206_;
}
}
static lean_object* _init_l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__2(void){
_start:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = lean_box(4);
v___x_1210_ = l_Lean_Declaration_getNames(v___x_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9___redArg(lean_object* v_as_x27_1217_, lean_object* v_b_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
if (!lean_is_scalar(v_as_x27_1217_))
{
lean_object* v_head_1223_; lean_object* v_tail_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___y_1227_; uint8_t v___y_1228_; 
v_head_1223_ = lean_ctor_get(v_as_x27_1217_, 0);
v_tail_1224_ = lean_ctor_get(v_as_x27_1217_, 1);
v___x_1225_ = lean_box(0);
lean_inc(v_head_1223_);
v___x_1226_ = l_Lean_ConstantInfo_getUsedConstantsAsSet(v_head_1223_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants(v___x_1226_, v___y_1219_, v___y_1220_);
v___y_1227_ = _res.v0;
v___y_1228_ = _res.v1;
}
if (v___y_1228_ == 0)
{
lean_dec(v___y_1227_);
v_as_x27_1217_ = v_tail_1224_;
v_b_1218_ = v___x_1225_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1227_, v___y_1228_};
return _res;
}
}
else
{
uint8_t v_tag_1222_; 
v_tag_1222_ = 0;
struct lean_results_1 _res = {v_b_1218_, v_tag_1222_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12___redArg(lean_object* v_as_x27_1231_, lean_object* v_b_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
if (!lean_is_scalar(v_as_x27_1231_))
{
lean_object* v_head_1237_; lean_object* v_tail_1238_; lean_object* v_fst_1239_; lean_object* v_snd_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___y_1244_; uint8_t v___y_1245_; 
v_head_1237_ = lean_ctor_get(v_as_x27_1231_, 0);
v_tail_1238_ = lean_ctor_get(v_as_x27_1231_, 1);
v_fst_1239_ = lean_ctor_get(v_head_1237_, 0);
v_snd_1240_ = lean_ctor_get(v_head_1237_, 1);
v___x_1241_ = lean_box(0);
lean_inc(v_fst_1239_);
v___x_1242_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_1242_, 0, v_fst_1239_);
v___x_1243_ = l_Lean_ConstantInfo_getUsedConstantsAsSet(v___x_1242_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants(v___x_1243_, v___y_1233_, v___y_1234_);
v___y_1244_ = _res.v0;
v___y_1245_ = _res.v1;
}
if (v___y_1245_ == 0)
{
lean_object* v___y_1246_; uint8_t v___y_1247_; 
lean_dec(v___y_1244_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9___redArg(v_snd_1240_, v___x_1241_, v___y_1233_, v___y_1234_);
v___y_1246_ = _res.v0;
v___y_1247_ = _res.v1;
}
if (v___y_1247_ == 0)
{
lean_dec(v___y_1246_);
v_as_x27_1231_ = v_tail_1238_;
v_b_1232_ = v___x_1241_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1246_, v___y_1247_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1244_, v___y_1245_};
return _res;
}
}
else
{
uint8_t v_tag_1236_; 
v_tag_1236_ = 0;
struct lean_results_1 _res = {v_b_1232_, v_tag_1236_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__11(void){
_start:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1253_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__10));
v___x_1254_ = lean_unsigned_to_nat(50u);
v___x_1255_ = lean_unsigned_to_nat(76u);
v___x_1256_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__9));
v___x_1257_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__8));
v___x_1258_ = l_mkPanicMessageWithDecl(v___x_1257_, v___x_1256_, v___x_1255_, v___x_1254_, v___x_1253_);
return v___x_1258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant(lean_object* v_name_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_){
_start:
{
lean_object* v___f_1263_; lean_object* v___y_1264_; uint8_t v___y_1265_; 
lean_inc_n(v_name_1259_, 2);
v___f_1263_ = lean_alloc_closure((void*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0___boxed), 5, 1);
lean_closure_set(v___f_1263_, 0, v_name_1259_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_isTodo___redArg(v_name_1259_, v_a_1261_);
v___y_1264_ = _res.v0;
v___y_1265_ = _res.v1;
}
if (v___y_1265_ == 0)
{
uint8_t v___x_1266_; 
v___x_1266_ = lean_unbox(v___y_1264_);
lean_dec(v___y_1264_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; uint8_t v_tag_1268_; 
lean_dec_ref(v___f_1263_);
lean_dec(v_name_1259_);
v___x_1267_ = lean_box(0);
v_tag_1268_ = 0;
struct lean_results_1 _res = {v___x_1267_, v_tag_1268_};
return _res;
}
else
{
lean_object* v___x_1269_; 
v___x_1269_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(v_a_1260_, v_name_1259_);
if (lean_obj_tag(v___x_1269_) == 1)
{
lean_object* v_val_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1466_; 
v_val_1270_ = lean_ctor_get(v___x_1269_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1269_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1272_ = v___x_1269_;
v_isShared_1273_ = v_isSharedCheck_1466_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_val_1270_);
lean_dec(v___x_1269_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1466_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v___x_1274_; lean_object* v___y_1275_; uint8_t v___y_1276_; 
lean_inc(v_val_1270_);
v___x_1274_ = l_Lean_ConstantInfo_getUsedConstantsAsSet(v_val_1270_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants(v___x_1274_, v_a_1260_, v_a_1261_);
v___y_1275_ = _res.v0;
v___y_1276_ = _res.v1;
}
if (v___y_1276_ == 0)
{
lean_object* v___x_1277_; lean_object* v_pending_1278_; uint8_t v___x_1279_; lean_object* v_a_1281_; lean_object* v___y_1294_; 
lean_dec(v___y_1275_);
v___x_1277_ = lean_st_ref_get(v_a_1261_);
v_pending_1278_ = lean_ctor_get(v___x_1277_, 2);
lean_inc(v_pending_1278_);
lean_dec(v___x_1277_);
v___x_1279_ = l_Lean_NameSet_contains(v_pending_1278_, v_name_1259_);
lean_dec(v_pending_1278_);
if (v___x_1279_ == 0)
{
lean_object* v___x_1299_; uint8_t v_tag_1300_; 
lean_del_object(v___x_1272_);
lean_dec(v_val_1270_);
lean_dec_ref(v___f_1263_);
lean_dec(v_name_1259_);
v___x_1299_ = lean_box(0);
v_tag_1300_ = 0;
struct lean_results_1 _res = {v___x_1299_, v_tag_1300_};
return _res;
}
else
{
switch(lean_obj_tag(v_val_1270_))
{
case 0:
{
lean_object* v_val_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1311_; 
lean_dec_ref(v___f_1263_);
v_val_1301_ = lean_ctor_get(v_val_1270_, 0);
v_isSharedCheck_1311_ = !lean_is_exclusive(v_val_1270_);
if (v_isSharedCheck_1311_ == 0)
{
v___x_1303_ = v_val_1270_;
v_isShared_1304_ = v_isSharedCheck_1311_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_val_1301_);
lean_dec(v_val_1270_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1311_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1306_; 
if (v_isShared_1304_ == 0)
{
v___x_1306_ = v___x_1303_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v_val_1301_);
v___x_1306_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___y_1307_; uint8_t v___y_1308_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(v___x_1306_, v_a_1261_);
v___y_1307_ = _res.v0;
v___y_1308_ = _res.v1;
}
lean_dec_ref(v___x_1306_);
if (v___y_1308_ == 0)
{
lean_object* v___x_1309_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(v_name_1259_, v___y_1307_, v_a_1260_, v_a_1261_);
v___x_1309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1309_, 0, _res.v0);
}
v___y_1294_ = v___x_1309_;
goto v___jp_1293_;
}
else
{
v_a_1281_ = v___y_1307_;
goto v___jp_1280_;
}
}
}
}
case 1:
{
lean_object* v_val_1312_; lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1322_; 
lean_dec_ref(v___f_1263_);
v_val_1312_ = lean_ctor_get(v_val_1270_, 0);
v_isSharedCheck_1322_ = !lean_is_exclusive(v_val_1270_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1314_ = v_val_1270_;
v_isShared_1315_ = v_isSharedCheck_1322_;
goto v_resetjp_1313_;
}
else
{
lean_inc(v_val_1312_);
lean_dec(v_val_1270_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1322_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
lean_object* v___x_1317_; 
if (v_isShared_1315_ == 0)
{
v___x_1317_ = v___x_1314_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v_val_1312_);
v___x_1317_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
lean_object* v___y_1318_; uint8_t v___y_1319_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(v___x_1317_, v_a_1261_);
v___y_1318_ = _res.v0;
v___y_1319_ = _res.v1;
}
lean_dec_ref(v___x_1317_);
if (v___y_1319_ == 0)
{
lean_object* v___x_1320_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(v_name_1259_, v___y_1318_, v_a_1260_, v_a_1261_);
v___x_1320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1320_, 0, _res.v0);
}
v___y_1294_ = v___x_1320_;
goto v___jp_1293_;
}
else
{
v_a_1281_ = v___y_1318_;
goto v___jp_1280_;
}
}
}
}
case 2:
{
lean_object* v_val_1323_; lean_object* v___f_1324_; lean_object* v___x_1325_; lean_object* v_env_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v_val_1323_ = lean_ctor_get(v_val_1270_, 0);
lean_inc_ref_n(v_val_1323_, 2);
lean_inc_ref(v___f_1263_);
v___f_1324_ = lean_alloc_closure((void*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__1___boxed), 6, 2);
lean_closure_set(v___f_1324_, 0, v_val_1323_);
lean_closure_set(v___f_1324_, 1, v___f_1263_);
v___x_1325_ = lean_st_ref_get(v_a_1261_);
v_env_1329_ = lean_ctor_get(v___x_1325_, 0);
lean_inc_ref(v_env_1329_);
lean_dec(v___x_1325_);
v___x_1330_ = l_Lean_ConstantInfo_name(v_val_1270_);
lean_dec_ref_known(v_val_1270_, 1);
v___x_1331_ = lean_environment_find(v_env_1329_, v___x_1330_);
lean_dec(v___x_1330_);
lean_dec_ref(v_env_1329_);
if (lean_obj_tag(v___x_1331_) == 1)
{
lean_object* v_val_1332_; 
v_val_1332_ = lean_ctor_get(v___x_1331_, 0);
if (lean_obj_tag(v_val_1332_) == 2)
{
lean_object* v_toConstantVal_1333_; lean_object* v_val_1334_; lean_object* v_toConstantVal_1335_; lean_object* v_all_1336_; lean_object* v_name_1337_; lean_object* v_levelParams_1338_; lean_object* v_type_1339_; lean_object* v_all_1340_; lean_object* v_name_1341_; lean_object* v_levelParams_1342_; lean_object* v_type_1343_; uint8_t v___x_1344_; 
lean_inc_ref(v_val_1332_);
lean_dec_ref_known(v___x_1331_, 1);
lean_dec_ref(v___f_1324_);
v_toConstantVal_1333_ = lean_ctor_get(v_val_1323_, 0);
v_val_1334_ = lean_ctor_get(v_val_1332_, 0);
lean_inc_ref(v_val_1334_);
lean_dec_ref_known(v_val_1332_, 1);
v_toConstantVal_1335_ = lean_ctor_get(v_val_1334_, 0);
lean_inc_ref(v_toConstantVal_1335_);
v_all_1336_ = lean_ctor_get(v_val_1323_, 2);
v_name_1337_ = lean_ctor_get(v_toConstantVal_1333_, 0);
v_levelParams_1338_ = lean_ctor_get(v_toConstantVal_1333_, 1);
v_type_1339_ = lean_ctor_get(v_toConstantVal_1333_, 2);
v_all_1340_ = lean_ctor_get(v_val_1334_, 2);
lean_inc(v_all_1340_);
lean_dec_ref(v_val_1334_);
v_name_1341_ = lean_ctor_get(v_toConstantVal_1335_, 0);
lean_inc(v_name_1341_);
v_levelParams_1342_ = lean_ctor_get(v_toConstantVal_1335_, 1);
lean_inc(v_levelParams_1342_);
v_type_1343_ = lean_ctor_get(v_toConstantVal_1335_, 2);
lean_inc_ref(v_type_1343_);
lean_dec_ref(v_toConstantVal_1335_);
v___x_1344_ = lean_name_eq(v_name_1337_, v_name_1341_);
lean_dec(v_name_1341_);
if (v___x_1344_ == 0)
{
lean_dec_ref(v_type_1343_);
lean_dec(v_levelParams_1342_);
lean_dec(v_all_1340_);
goto v___jp_1326_;
}
else
{
uint8_t v___x_1345_; 
v___x_1345_ = lean_expr_eqv(v_type_1339_, v_type_1343_);
lean_dec_ref(v_type_1343_);
if (v___x_1345_ == 0)
{
lean_dec(v_levelParams_1342_);
lean_dec(v_all_1340_);
goto v___jp_1326_;
}
else
{
uint8_t v___x_1346_; 
v___x_1346_ = l_List_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__3(v_levelParams_1338_, v_levelParams_1342_);
lean_dec(v_levelParams_1342_);
if (v___x_1346_ == 0)
{
lean_dec(v_all_1340_);
goto v___jp_1326_;
}
else
{
uint8_t v___x_1347_; 
v___x_1347_ = l_List_beq___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__3(v_all_1336_, v_all_1340_);
lean_dec(v_all_1340_);
if (v___x_1347_ == 0)
{
goto v___jp_1326_;
}
else
{
lean_object* v___x_1348_; uint8_t v_tag_1349_; 
lean_dec_ref(v_val_1323_);
lean_del_object(v___x_1272_);
lean_dec_ref(v___f_1263_);
lean_dec(v_name_1259_);
v___x_1348_ = lean_box(0);
v_tag_1349_ = 0;
struct lean_results_1 _res = {v___x_1348_, v_tag_1349_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1350_; 
lean_dec_ref(v_val_1323_);
lean_dec_ref(v___f_1263_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__2(v___f_1324_, v___x_1331_, v_a_1260_, v_a_1261_);
v___x_1350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1350_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1331_, 1);
v___y_1294_ = v___x_1350_;
goto v___jp_1293_;
}
}
else
{
lean_object* v___x_1351_; 
lean_dec_ref(v_val_1323_);
lean_dec_ref(v___f_1263_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__2(v___f_1324_, v___x_1331_, v_a_1260_, v_a_1261_);
v___x_1351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1351_, 0, _res.v0);
}
lean_dec(v___x_1331_);
v___y_1294_ = v___x_1351_;
goto v___jp_1293_;
}
v___jp_1326_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1327_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__1(v_val_1323_, v___f_1263_, v___x_1327_, v_a_1260_, v_a_1261_);
v___x_1328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1328_, 0, _res.v0);
}
v___y_1294_ = v___x_1328_;
goto v___jp_1293_;
}
}
case 3:
{
lean_object* v_val_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1362_; 
lean_dec_ref(v___f_1263_);
v_val_1352_ = lean_ctor_get(v_val_1270_, 0);
v_isSharedCheck_1362_ = !lean_is_exclusive(v_val_1270_);
if (v_isSharedCheck_1362_ == 0)
{
v___x_1354_ = v_val_1270_;
v_isShared_1355_ = v_isSharedCheck_1362_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_val_1352_);
lean_dec(v_val_1270_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1362_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___x_1357_; 
if (v_isShared_1355_ == 0)
{
v___x_1357_ = v___x_1354_;
goto v_reusejp_1356_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v_val_1352_);
v___x_1357_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1356_;
}
v_reusejp_1356_:
{
lean_object* v___y_1358_; uint8_t v___y_1359_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(v___x_1357_, v_a_1261_);
v___y_1358_ = _res.v0;
v___y_1359_ = _res.v1;
}
lean_dec_ref(v___x_1357_);
if (v___y_1359_ == 0)
{
lean_object* v___x_1360_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(v_name_1259_, v___y_1358_, v_a_1260_, v_a_1261_);
v___x_1360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1360_, 0, _res.v0);
}
v___y_1294_ = v___x_1360_;
goto v___jp_1293_;
}
else
{
v_a_1281_ = v___y_1358_;
goto v___jp_1280_;
}
}
}
}
case 4:
{
lean_object* v___x_1364_; uint8_t v_isShared_1365_; uint8_t v_isSharedCheck_1388_; 
lean_dec_ref(v___f_1263_);
v_isSharedCheck_1388_ = !lean_is_exclusive(v_val_1270_);
if (v_isSharedCheck_1388_ == 0)
{
lean_object* v_unused_1389_; 
v_unused_1389_ = lean_ctor_get(v_val_1270_, 0);
lean_dec(v_unused_1389_);
v___x_1364_ = v_val_1270_;
v_isShared_1365_ = v_isSharedCheck_1388_;
goto v_resetjp_1363_;
}
else
{
lean_dec(v_val_1270_);
v___x_1364_ = lean_box(0);
v_isShared_1365_ = v_isSharedCheck_1388_;
goto v_resetjp_1363_;
}
v_resetjp_1363_:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
v___x_1366_ = lean_box(4);
v___x_1367_ = lean_obj_once(&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__2, &l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__2_once, _init_l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__2);
v___x_1368_ = l_List_elem___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__4(v_name_1259_, v___x_1367_);
if (v___x_1368_ == 0)
{
lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1375_; 
v___x_1369_ = ((lean_object*)(l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__0));
lean_inc(v_name_1259_);
v___x_1370_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1259_, v___x_1279_);
v___x_1371_ = lean_string_append(v___x_1369_, v___x_1370_);
lean_dec_ref(v___x_1370_);
v___x_1372_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__3));
v___x_1373_ = lean_string_append(v___x_1371_, v___x_1372_);
if (v_isShared_1365_ == 0)
{
lean_ctor_set_tag(v___x_1364_, 18);
lean_ctor_set(v___x_1364_, 0, v___x_1373_);
v___x_1375_ = v___x_1364_;
goto v_reusejp_1374_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v___x_1373_);
v___x_1375_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1374_;
}
v_reusejp_1374_:
{
v_a_1281_ = v___x_1375_;
goto v___jp_1280_;
}
}
else
{
lean_object* v___x_1377_; lean_object* v___y_1378_; uint8_t v___y_1379_; 
lean_del_object(v___x_1364_);
v___x_1377_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6___redArg(v___x_1367_, v___x_1377_, v_a_1261_);
v___y_1378_ = _res.v0;
v___y_1379_ = _res.v1;
}
if (v___y_1379_ == 0)
{
lean_object* v___x_1380_; lean_object* v___y_1381_; uint8_t v___y_1382_; 
lean_dec(v___y_1378_);
v___x_1380_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__5));
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant(v___x_1380_, v_a_1260_, v_a_1261_);
v___y_1381_ = _res.v0;
v___y_1382_ = _res.v1;
}
if (v___y_1382_ == 0)
{
lean_object* v___y_1383_; uint8_t v___y_1384_; 
lean_dec(v___y_1381_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(v___x_1366_, v_a_1261_);
v___y_1383_ = _res.v0;
v___y_1384_ = _res.v1;
}
if (v___y_1384_ == 0)
{
lean_object* v___y_1385_; uint8_t v___y_1386_; 
lean_dec(v___y_1383_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg(v___x_1279_, v___x_1367_, v___x_1377_, v_a_1260_, v_a_1261_);
v___y_1385_ = _res.v0;
v___y_1386_ = _res.v1;
}
if (v___y_1386_ == 0)
{
lean_object* v___x_1387_; 
lean_dec(v___y_1385_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(v_name_1259_, v___x_1377_, v_a_1260_, v_a_1261_);
v___x_1387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1387_, 0, _res.v0);
}
v___y_1294_ = v___x_1387_;
goto v___jp_1293_;
}
else
{
v_a_1281_ = v___y_1385_;
goto v___jp_1280_;
}
}
else
{
v_a_1281_ = v___y_1383_;
goto v___jp_1280_;
}
}
else
{
v_a_1281_ = v___y_1381_;
goto v___jp_1280_;
}
}
else
{
v_a_1281_ = v___y_1378_;
goto v___jp_1280_;
}
}
}
}
case 5:
{
lean_object* v_val_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1425_; 
lean_dec_ref(v___f_1263_);
v_val_1390_ = lean_ctor_get(v_val_1270_, 0);
v_isSharedCheck_1425_ = !lean_is_exclusive(v_val_1270_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1392_ = v_val_1270_;
v_isShared_1393_ = v_isSharedCheck_1425_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_val_1390_);
lean_dec(v_val_1270_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1425_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v_toConstantVal_1394_; lean_object* v_numParams_1395_; lean_object* v_all_1396_; uint8_t v___x_1397_; 
v_toConstantVal_1394_ = lean_ctor_get(v_val_1390_, 0);
lean_inc_ref(v_toConstantVal_1394_);
v_numParams_1395_ = lean_ctor_get(v_val_1390_, 1);
lean_inc(v_numParams_1395_);
v_all_1396_ = lean_ctor_get(v_val_1390_, 3);
lean_inc(v_all_1396_);
lean_dec_ref(v_val_1390_);
v___x_1397_ = l_List_elem___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__4(v_name_1259_, v_all_1396_);
if (v___x_1397_ == 0)
{
lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1404_; 
lean_dec(v_all_1396_);
lean_dec(v_numParams_1395_);
lean_dec_ref(v_toConstantVal_1394_);
v___x_1398_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__6));
lean_inc(v_name_1259_);
v___x_1399_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1259_, v___x_1279_);
v___x_1400_ = lean_string_append(v___x_1398_, v___x_1399_);
lean_dec_ref(v___x_1399_);
v___x_1401_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__7));
v___x_1402_ = lean_string_append(v___x_1400_, v___x_1401_);
if (v_isShared_1393_ == 0)
{
lean_ctor_set_tag(v___x_1392_, 18);
lean_ctor_set(v___x_1392_, 0, v___x_1402_);
v___x_1404_ = v___x_1392_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v___x_1402_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
v_a_1281_ = v___x_1404_;
goto v___jp_1280_;
}
}
else
{
lean_object* v_levelParams_1406_; lean_object* v___x_1407_; lean_object* v___y_1408_; uint8_t v___y_1409_; 
lean_del_object(v___x_1392_);
v_levelParams_1406_ = lean_ctor_get(v_toConstantVal_1394_, 1);
lean_inc(v_levelParams_1406_);
lean_dec_ref(v_toConstantVal_1394_);
v___x_1407_ = lean_box(0);
lean_inc(v_name_1259_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg(v___x_1279_, v_name_1259_, v_all_1396_, v___x_1407_, v_a_1260_);
v___y_1408_ = _res.v0;
v___y_1409_ = _res.v1;
}
if (v___y_1409_ == 0)
{
lean_object* v___x_1410_; lean_object* v___y_1411_; uint8_t v___y_1412_; 
v___x_1410_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10___redArg(v___y_1408_, v___x_1410_, v_a_1261_);
v___y_1411_ = _res.v0;
v___y_1412_ = _res.v1;
}
if (v___y_1412_ == 0)
{
lean_object* v___y_1413_; uint8_t v___y_1414_; 
lean_dec(v___y_1411_);
lean_inc(v___y_1408_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__11(v___x_1279_, v___y_1408_, v___x_1407_, v_a_1260_, v_a_1261_);
v___y_1413_ = _res.v0;
v___y_1414_ = _res.v1;
}
if (v___y_1414_ == 0)
{
lean_object* v___y_1415_; uint8_t v___y_1416_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12___redArg(v___y_1413_, v___x_1410_, v_a_1260_, v_a_1261_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
if (v___y_1416_ == 0)
{
lean_object* v___x_1417_; uint8_t v___x_1418_; lean_object* v___x_1419_; lean_object* v___y_1420_; uint8_t v___y_1421_; 
lean_dec(v___y_1415_);
v___x_1417_ = l_List_mapTR_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__13(v___y_1413_, v___x_1407_);
v___x_1418_ = 0;
v___x_1419_ = lean_alloc_ctor(6, 3, 1);
lean_ctor_set(v___x_1419_, 0, v_levelParams_1406_);
lean_ctor_set(v___x_1419_, 1, v_numParams_1395_);
lean_ctor_set(v___x_1419_, 2, v___x_1417_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*3, v___x_1418_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_addDecl___redArg(v___x_1419_, v_a_1261_);
v___y_1420_ = _res.v0;
v___y_1421_ = _res.v1;
}
lean_dec_ref_known(v___x_1419_, 3);
if (v___y_1421_ == 0)
{
lean_object* v___y_1422_; uint8_t v___y_1423_; 
lean_dec(v___y_1420_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg(v___x_1279_, v___y_1408_, v___x_1410_, v_a_1261_);
v___y_1422_ = _res.v0;
v___y_1423_ = _res.v1;
}
lean_dec(v___y_1408_);
if (v___y_1423_ == 0)
{
lean_object* v___x_1424_; 
lean_dec(v___y_1422_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(v_name_1259_, v___x_1410_, v_a_1260_, v_a_1261_);
v___x_1424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1424_, 0, _res.v0);
}
v___y_1294_ = v___x_1424_;
goto v___jp_1293_;
}
else
{
v_a_1281_ = v___y_1422_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1408_);
v_a_1281_ = v___y_1420_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1413_);
lean_dec(v___y_1408_);
lean_dec(v_levelParams_1406_);
lean_dec(v_numParams_1395_);
v_a_1281_ = v___y_1415_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1408_);
lean_dec(v_levelParams_1406_);
lean_dec(v_numParams_1395_);
v_a_1281_ = v___y_1413_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v___y_1408_);
lean_dec(v_levelParams_1406_);
lean_dec(v_numParams_1395_);
v_a_1281_ = v___y_1411_;
goto v___jp_1280_;
}
}
else
{
lean_dec(v_levelParams_1406_);
lean_dec(v_numParams_1395_);
v_a_1281_ = v___y_1408_;
goto v___jp_1280_;
}
}
}
}
case 6:
{
lean_object* v_val_1426_; lean_object* v___x_1427_; lean_object* v_toConstantVal_1428_; lean_object* v_env_1429_; lean_object* v_remaining_1430_; lean_object* v_pending_1431_; lean_object* v_postponedConstructors_1432_; lean_object* v_postponedRecursors_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1445_; 
lean_dec_ref(v___f_1263_);
v_val_1426_ = lean_ctor_get(v_val_1270_, 0);
lean_inc_ref(v_val_1426_);
lean_dec_ref_known(v_val_1270_, 1);
v___x_1427_ = lean_st_ref_take(v_a_1261_);
v_toConstantVal_1428_ = lean_ctor_get(v_val_1426_, 0);
lean_inc_ref(v_toConstantVal_1428_);
lean_dec_ref(v_val_1426_);
v_env_1429_ = lean_ctor_get(v___x_1427_, 0);
v_remaining_1430_ = lean_ctor_get(v___x_1427_, 1);
v_pending_1431_ = lean_ctor_get(v___x_1427_, 2);
v_postponedConstructors_1432_ = lean_ctor_get(v___x_1427_, 3);
v_postponedRecursors_1433_ = lean_ctor_get(v___x_1427_, 4);
v_isSharedCheck_1445_ = !lean_is_exclusive(v___x_1427_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1435_ = v___x_1427_;
v_isShared_1436_ = v_isSharedCheck_1445_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_postponedRecursors_1433_);
lean_inc(v_postponedConstructors_1432_);
lean_inc(v_pending_1431_);
lean_inc(v_remaining_1430_);
lean_inc(v_env_1429_);
lean_dec(v___x_1427_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1445_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v_name_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1441_; 
v_name_1437_ = lean_ctor_get(v_toConstantVal_1428_, 0);
lean_inc(v_name_1437_);
lean_dec_ref(v_toConstantVal_1428_);
v___x_1438_ = lean_box(0);
v___x_1439_ = l_Lean_NameSet_insert(v_postponedConstructors_1432_, v_name_1437_);
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 3, v___x_1439_);
v___x_1441_ = v___x_1435_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v_env_1429_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v_remaining_1430_);
lean_ctor_set(v_reuseFailAlloc_1444_, 2, v_pending_1431_);
lean_ctor_set(v_reuseFailAlloc_1444_, 3, v___x_1439_);
lean_ctor_set(v_reuseFailAlloc_1444_, 4, v_postponedRecursors_1433_);
v___x_1441_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1442_ = lean_st_ref_put(v_a_1261_, v___x_1441_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(v_name_1259_, v___x_1438_, v_a_1260_, v_a_1261_);
v___x_1443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1443_, 0, _res.v0);
}
v___y_1294_ = v___x_1443_;
goto v___jp_1293_;
}
}
}
case 7:
{
lean_object* v_val_1446_; lean_object* v___x_1447_; lean_object* v_toConstantVal_1448_; lean_object* v_env_1449_; lean_object* v_remaining_1450_; lean_object* v_pending_1451_; lean_object* v_postponedConstructors_1452_; lean_object* v_postponedRecursors_1453_; lean_object* v___x_1455_; uint8_t v_isShared_1456_; uint8_t v_isSharedCheck_1465_; 
lean_dec_ref(v___f_1263_);
v_val_1446_ = lean_ctor_get(v_val_1270_, 0);
lean_inc_ref(v_val_1446_);
lean_dec_ref_known(v_val_1270_, 1);
v___x_1447_ = lean_st_ref_take(v_a_1261_);
v_toConstantVal_1448_ = lean_ctor_get(v_val_1446_, 0);
lean_inc_ref(v_toConstantVal_1448_);
lean_dec_ref(v_val_1446_);
v_env_1449_ = lean_ctor_get(v___x_1447_, 0);
v_remaining_1450_ = lean_ctor_get(v___x_1447_, 1);
v_pending_1451_ = lean_ctor_get(v___x_1447_, 2);
v_postponedConstructors_1452_ = lean_ctor_get(v___x_1447_, 3);
v_postponedRecursors_1453_ = lean_ctor_get(v___x_1447_, 4);
v_isSharedCheck_1465_ = !lean_is_exclusive(v___x_1447_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1455_ = v___x_1447_;
v_isShared_1456_ = v_isSharedCheck_1465_;
goto v_resetjp_1454_;
}
else
{
lean_inc(v_postponedRecursors_1453_);
lean_inc(v_postponedConstructors_1452_);
lean_inc(v_pending_1451_);
lean_inc(v_remaining_1450_);
lean_inc(v_env_1449_);
lean_dec(v___x_1447_);
v___x_1455_ = lean_box(0);
v_isShared_1456_ = v_isSharedCheck_1465_;
goto v_resetjp_1454_;
}
v_resetjp_1454_:
{
lean_object* v_name_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1461_; 
v_name_1457_ = lean_ctor_get(v_toConstantVal_1448_, 0);
lean_inc(v_name_1457_);
lean_dec_ref(v_toConstantVal_1448_);
v___x_1458_ = lean_box(0);
v___x_1459_ = l_Lean_NameSet_insert(v_postponedRecursors_1453_, v_name_1457_);
if (v_isShared_1456_ == 0)
{
lean_ctor_set(v___x_1455_, 4, v___x_1459_);
v___x_1461_ = v___x_1455_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_env_1449_);
lean_ctor_set(v_reuseFailAlloc_1464_, 1, v_remaining_1450_);
lean_ctor_set(v_reuseFailAlloc_1464_, 2, v_pending_1451_);
lean_ctor_set(v_reuseFailAlloc_1464_, 3, v_postponedConstructors_1452_);
lean_ctor_set(v_reuseFailAlloc_1464_, 4, v___x_1459_);
v___x_1461_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
lean_object* v___x_1462_; lean_object* v___x_1463_; 
v___x_1462_ = lean_st_ref_put(v_a_1261_, v___x_1461_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___lam__0(v_name_1259_, v___x_1458_, v_a_1260_, v_a_1261_);
v___x_1463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1463_, 0, _res.v0);
}
v___y_1294_ = v___x_1463_;
goto v___jp_1293_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1290_; 
v___x_1282_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__0));
v___x_1283_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1259_, v___x_1279_);
v___x_1284_ = lean_string_append(v___x_1282_, v___x_1283_);
lean_dec_ref(v___x_1283_);
v___x_1285_ = ((lean_object*)(l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__1));
v___x_1286_ = lean_string_append(v___x_1284_, v___x_1285_);
v___x_1287_ = lean_io_error_to_string(v_a_1281_);
v___x_1288_ = lean_string_append(v___x_1286_, v___x_1287_);
lean_dec_ref(v___x_1287_);
if (v_isShared_1273_ == 0)
{
lean_ctor_set_tag(v___x_1272_, 18);
lean_ctor_set(v___x_1272_, 0, v___x_1288_);
v___x_1290_ = v___x_1272_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v___x_1288_);
v___x_1290_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
uint8_t v_tag_1291_; 
v_tag_1291_ = 1;
struct lean_results_1 _res = {v___x_1290_, v_tag_1291_};
return _res;
}
}
v___jp_1293_:
{
if (lean_ptr_tag(v___y_1294_) == 0)
{
lean_object* v_a_1295_; lean_object* v_a_1296_; uint8_t v_tag_1297_; 
lean_del_object(v___x_1272_);
lean_dec(v_name_1259_);
v_a_1295_ = lean_ctor_get(v___y_1294_, 0);
lean_inc(v_a_1295_);
lean_dec_ref_known(v___y_1294_, 1);
v_a_1296_ = lean_ctor_get(v_a_1295_, 0);
lean_inc(v_a_1296_);
lean_dec(v_a_1295_);
v_tag_1297_ = 0;
struct lean_results_1 _res = {v_a_1296_, v_tag_1297_};
return _res;
}
else
{
lean_object* v_a_1298_; 
v_a_1298_ = lean_ctor_get(v___y_1294_, 0);
lean_inc(v_a_1298_);
lean_dec_ref_known(v___y_1294_, 1);
v_a_1281_ = v_a_1298_;
goto v___jp_1280_;
}
}
}
else
{
lean_del_object(v___x_1272_);
lean_dec(v_val_1270_);
lean_dec_ref(v___f_1263_);
lean_dec(v_name_1259_);
struct lean_results_1 _res = {v___y_1275_, v___y_1276_};
return _res;
}
}
}
else
{
lean_object* v___x_1467_; 
lean_dec(v___x_1269_);
lean_dec_ref(v___f_1263_);
lean_dec(v_name_1259_);
v___x_1467_ = lean_obj_once(&l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__11, &l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__11_once, _init_l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___closed__11);
return l_panic___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__15(v___x_1467_, v_a_1260_, v_a_1261_);
}
}
}
else
{
uint8_t v_tag_1470_; 
lean_dec_ref(v___f_1263_);
lean_dec(v_name_1259_);
v_tag_1470_ = 1;
struct lean_results_1 _res = {v___y_1264_, v_tag_1470_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants_spec__17(lean_object* v_init_1471_, lean_object* v_x_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_){
_start:
{
if (!lean_is_scalar(v_x_1472_))
{
lean_object* v_k_1476_; lean_object* v_l_1477_; lean_object* v_r_1478_; lean_object* v___x_1479_; lean_object* v___y_1480_; uint8_t v___y_1481_; 
v_k_1476_ = lean_ctor_get(v_x_1472_, 1);
lean_inc(v_k_1476_);
v_l_1477_ = lean_ctor_get(v_x_1472_, 3);
lean_inc(v_l_1477_);
v_r_1478_ = lean_ctor_get(v_x_1472_, 4);
lean_inc(v_r_1478_);
lean_dec_ref_known(v_x_1472_, 5);
v___x_1479_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants_spec__17(v_init_1471_, v_l_1477_, v___y_1473_, v___y_1474_);
v___y_1480_ = _res.v0;
v___y_1481_ = _res.v1;
}
if (v___y_1481_ == 0)
{
lean_object* v___y_1482_; uint8_t v___y_1483_; 
lean_dec(v___y_1480_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant(v_k_1476_, v___y_1473_, v___y_1474_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
if (v___y_1483_ == 0)
{
lean_dec(v___y_1482_);
v_init_1471_ = v___x_1479_;
v_x_1472_ = v_r_1478_;
goto _start;
}
else
{
uint8_t v_tag_1486_; 
lean_dec(v_r_1478_);
v_tag_1486_ = 1;
struct lean_results_1 _res = {v___y_1482_, v_tag_1486_};
return _res;
}
}
else
{
lean_dec(v_r_1478_);
lean_dec(v_k_1476_);
struct lean_results_1 _res = {v___y_1480_, v___y_1481_};
return _res;
}
}
else
{
lean_object* v___x_1487_; uint8_t v_tag_1488_; 
v___x_1487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1487_, 0, v_init_1471_);
v_tag_1488_ = 0;
struct lean_results_1 _res = {v___x_1487_, v_tag_1488_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants(lean_object* v_names_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_){
_start:
{
lean_object* v___x_1493_; lean_object* v___y_1494_; uint8_t v___y_1495_; 
v___x_1493_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants_spec__17(v___x_1493_, v_names_1489_, v_a_1490_, v_a_1491_);
v___y_1494_ = _res.v0;
v___y_1495_ = _res.v1;
}
if (v___y_1495_ == 0)
{
uint8_t v_tag_1496_; 
lean_dec(v___y_1494_);
v_tag_1496_ = 0;
struct lean_results_1 _res = {v___x_1493_, v_tag_1496_};
return _res;
}
else
{
uint8_t v_tag_1497_; 
v_tag_1497_ = 1;
struct lean_results_1 _res = {v___y_1494_, v_tag_1497_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants___boxed(lean_object* v_names_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_){
_start:
{
lean_object* v_res_1502_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants(v_names_1498_, v_a_1499_, v_a_1500_);
v_res_1502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1502_, 0, _res.v0);
}
lean_dec(v_a_1500_);
lean_dec_ref(v_a_1499_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9___redArg___boxed(lean_object* v_as_x27_1503_, lean_object* v_b_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v_res_1508_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9___redArg(v_as_x27_1503_, v_b_1504_, v___y_1505_, v___y_1506_);
v_res_1508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1508_, 0, _res.v0);
}
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec(v_as_x27_1503_);
return v_res_1508_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12___redArg___boxed(lean_object* v_as_x27_1509_, lean_object* v_b_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v_res_1514_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12___redArg(v_as_x27_1509_, v_b_1510_, v___y_1511_, v___y_1512_);
v_res_1514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1514_, 0, _res.v0);
}
lean_dec(v___y_1512_);
lean_dec_ref(v___y_1511_);
lean_dec(v_as_x27_1509_);
return v_res_1514_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants_spec__17___boxed(lean_object* v_init_1515_, lean_object* v_x_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
lean_object* v_res_1520_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants_spec__17(v_init_1515_, v_x_1516_, v___y_1517_, v___y_1518_);
v_res_1520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1520_, 0, _res.v0);
}
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
return v_res_1520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant___boxed(lean_object* v_name_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_){
_start:
{
lean_object* v_res_1525_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant(v_name_1521_, v_a_1522_, v_a_1523_);
v_res_1525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1525_, 0, _res.v0);
}
lean_dec(v_a_1523_);
lean_dec_ref(v_a_1522_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1(lean_object* v_00_u03b2_1526_, lean_object* v_m_1527_, lean_object* v_a_1528_){
_start:
{
lean_object* v___x_1529_; 
v___x_1529_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(v_m_1527_, v_a_1528_);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___boxed(lean_object* v_00_u03b2_1530_, lean_object* v_m_1531_, lean_object* v_a_1532_){
_start:
{
lean_object* v_res_1533_; 
v_res_1533_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1(v_00_u03b2_1530_, v_m_1531_, v_a_1532_);
lean_dec(v_a_1532_);
lean_dec_ref(v_m_1531_);
return v_res_1533_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2(uint8_t v___x_1534_, lean_object* v_val_1535_, lean_object* v_x_1536_, lean_object* v_x_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_){
_start:
{
return l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___redArg(v___x_1534_, v_val_1535_, v_x_1536_, v_x_1537_, v___y_1538_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2___boxed(lean_object* v___x_1543_, lean_object* v_val_1544_, lean_object* v_x_1545_, lean_object* v_x_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
uint8_t v___x_45436__boxed_1550_; lean_object* v_res_1551_; 
v___x_45436__boxed_1550_ = lean_unbox(v___x_1543_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__2(v___x_45436__boxed_1550_, v_val_1544_, v_x_1545_, v_x_1546_, v___y_1547_, v___y_1548_);
v_res_1551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1551_, 0, _res.v0);
}
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
return v_res_1551_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6(lean_object* v_as_1552_, lean_object* v_as_x27_1553_, lean_object* v_b_1554_, lean_object* v_a_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6___redArg(v_as_x27_1553_, v_b_1554_, v___y_1557_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6___boxed(lean_object* v_as_1561_, lean_object* v_as_x27_1562_, lean_object* v_b_1563_, lean_object* v_a_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_){
_start:
{
lean_object* v_res_1568_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__6(v_as_1561_, v_as_x27_1562_, v_b_1563_, v_a_1564_, v___y_1565_, v___y_1566_);
v_res_1568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1568_, 0, _res.v0);
}
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec(v_as_x27_1562_);
lean_dec(v_as_1561_);
return v_res_1568_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7(uint8_t v___x_1569_, lean_object* v_as_1570_, lean_object* v_as_x27_1571_, lean_object* v_b_1572_, lean_object* v_a_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___redArg(v___x_1569_, v_as_x27_1571_, v_b_1572_, v___y_1574_, v___y_1575_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7___boxed(lean_object* v___x_1579_, lean_object* v_as_1580_, lean_object* v_as_x27_1581_, lean_object* v_b_1582_, lean_object* v_a_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_){
_start:
{
uint8_t v___x_45478__boxed_1587_; lean_object* v_res_1588_; 
v___x_45478__boxed_1587_ = lean_unbox(v___x_1579_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__7(v___x_45478__boxed_1587_, v_as_1580_, v_as_x27_1581_, v_b_1582_, v_a_1583_, v___y_1584_, v___y_1585_);
v_res_1588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1588_, 0, _res.v0);
}
lean_dec(v___y_1585_);
lean_dec_ref(v___y_1584_);
lean_dec(v_as_x27_1581_);
lean_dec(v_as_1580_);
return v_res_1588_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8(uint8_t v___x_1589_, lean_object* v_name_1590_, lean_object* v_x_1591_, lean_object* v_x_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
return l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg(v___x_1589_, v_name_1590_, v_x_1591_, v_x_1592_, v___y_1593_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___boxed(lean_object* v___x_1598_, lean_object* v_name_1599_, lean_object* v_x_1600_, lean_object* v_x_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
uint8_t v___x_45499__boxed_1605_; lean_object* v_res_1606_; 
v___x_45499__boxed_1605_ = lean_unbox(v___x_1598_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8(v___x_45499__boxed_1605_, v_name_1599_, v_x_1600_, v_x_1601_, v___y_1602_, v___y_1603_);
v_res_1606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1606_, 0, _res.v0);
}
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
return v_res_1606_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9(lean_object* v_as_1607_, lean_object* v_as_x27_1608_, lean_object* v_b_1609_, lean_object* v_a_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9___redArg(v_as_x27_1608_, v_b_1609_, v___y_1611_, v___y_1612_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9___boxed(lean_object* v_as_1616_, lean_object* v_as_x27_1617_, lean_object* v_b_1618_, lean_object* v_a_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_){
_start:
{
lean_object* v_res_1623_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__9(v_as_1616_, v_as_x27_1617_, v_b_1618_, v_a_1619_, v___y_1620_, v___y_1621_);
v_res_1623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1623_, 0, _res.v0);
}
lean_dec(v___y_1621_);
lean_dec_ref(v___y_1620_);
lean_dec(v_as_x27_1617_);
lean_dec(v_as_1616_);
return v_res_1623_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10(lean_object* v_as_1624_, lean_object* v_as_x27_1625_, lean_object* v_b_1626_, lean_object* v_a_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10___redArg(v_as_x27_1625_, v_b_1626_, v___y_1629_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10___boxed(lean_object* v_as_1633_, lean_object* v_as_x27_1634_, lean_object* v_b_1635_, lean_object* v_a_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
lean_object* v_res_1640_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__10(v_as_1633_, v_as_x27_1634_, v_b_1635_, v_a_1636_, v___y_1637_, v___y_1638_);
v_res_1640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1640_, 0, _res.v0);
}
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec(v_as_x27_1634_);
lean_dec(v_as_1633_);
return v_res_1640_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12(lean_object* v_as_1641_, lean_object* v_as_x27_1642_, lean_object* v_b_1643_, lean_object* v_a_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12___redArg(v_as_x27_1642_, v_b_1643_, v___y_1645_, v___y_1646_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12___boxed(lean_object* v_as_1650_, lean_object* v_as_x27_1651_, lean_object* v_b_1652_, lean_object* v_a_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_){
_start:
{
lean_object* v_res_1657_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__12(v_as_1650_, v_as_x27_1651_, v_b_1652_, v_a_1653_, v___y_1654_, v___y_1655_);
v_res_1657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1657_, 0, _res.v0);
}
lean_dec(v___y_1655_);
lean_dec_ref(v___y_1654_);
lean_dec(v_as_x27_1651_);
lean_dec(v_as_1650_);
return v_res_1657_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14(uint8_t v___x_1658_, lean_object* v_as_1659_, lean_object* v_as_x27_1660_, lean_object* v_b_1661_, lean_object* v_a_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___redArg(v___x_1658_, v_as_x27_1660_, v_b_1661_, v___y_1664_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14___boxed(lean_object* v___x_1668_, lean_object* v_as_1669_, lean_object* v_as_x27_1670_, lean_object* v_b_1671_, lean_object* v_a_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_){
_start:
{
uint8_t v___x_45577__boxed_1676_; lean_object* v_res_1677_; 
v___x_45577__boxed_1676_ = lean_unbox(v___x_1668_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__14(v___x_45577__boxed_1676_, v_as_1669_, v_as_x27_1670_, v_b_1671_, v_a_1672_, v___y_1673_, v___y_1674_);
v_res_1677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1677_, 0, _res.v0);
}
lean_dec(v___y_1674_);
lean_dec_ref(v___y_1673_);
lean_dec(v_as_x27_1670_);
lean_dec(v_as_1669_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1(lean_object* v_00_u03b2_1678_, lean_object* v_a_1679_, lean_object* v_x_1680_){
_start:
{
lean_object* v___x_1681_; 
v___x_1681_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1___redArg(v_a_1679_, v_x_1680_);
return v___x_1681_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1682_, lean_object* v_a_1683_, lean_object* v_x_1684_){
_start:
{
lean_object* v_res_1685_; 
v_res_1685_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1_spec__1(v_00_u03b2_1682_, v_a_1683_, v_x_1684_);
lean_dec(v_x_1684_);
lean_dec(v_a_1683_);
return v_res_1685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0(lean_object* v_init_1688_, lean_object* v_x_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_){
_start:
{
if (!lean_is_scalar(v_x_1689_))
{
lean_object* v_k_1693_; lean_object* v_l_1694_; lean_object* v_r_1695_; lean_object* v___x_1703_; lean_object* v___y_1704_; uint8_t v___y_1705_; 
v_k_1693_ = lean_ctor_get(v_x_1689_, 1);
lean_inc(v_k_1693_);
v_l_1694_ = lean_ctor_get(v_x_1689_, 3);
lean_inc(v_l_1694_);
v_r_1695_ = lean_ctor_get(v_x_1689_, 4);
lean_inc(v_r_1695_);
lean_dec_ref_known(v_x_1689_, 5);
v___x_1703_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0(v_init_1688_, v_l_1694_, v___y_1690_, v___y_1691_);
v___y_1704_ = _res.v0;
v___y_1705_ = _res.v1;
}
if (v___y_1705_ == 0)
{
lean_object* v___x_1706_; lean_object* v_env_1707_; lean_object* v___x_1708_; 
lean_dec(v___y_1704_);
v___x_1706_ = lean_st_ref_get(v___y_1691_);
v_env_1707_ = lean_ctor_get(v___x_1706_, 0);
lean_inc_ref(v_env_1707_);
lean_dec(v___x_1706_);
v___x_1708_ = lean_environment_find(v_env_1707_, v_k_1693_);
lean_dec_ref(v_env_1707_);
if (lean_obj_tag(v___x_1708_) == 1)
{
lean_object* v_val_1709_; 
v_val_1709_ = lean_ctor_get(v___x_1708_, 0);
lean_inc(v_val_1709_);
lean_dec_ref_known(v___x_1708_, 1);
if (lean_obj_tag(v_val_1709_) == 6)
{
lean_object* v_val_1710_; lean_object* v___x_1711_; 
v_val_1710_ = lean_ctor_get(v_val_1709_, 0);
lean_inc_ref(v_val_1710_);
lean_dec_ref_known(v_val_1709_, 1);
v___x_1711_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(v___y_1690_, v_k_1693_);
if (lean_obj_tag(v___x_1711_) == 1)
{
lean_object* v_val_1712_; 
v_val_1712_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_val_1712_);
lean_dec_ref_known(v___x_1711_, 1);
if (lean_obj_tag(v_val_1712_) == 6)
{
lean_object* v_val_1713_; uint8_t v___x_1714_; 
v_val_1713_ = lean_ctor_get(v_val_1712_, 0);
lean_inc_ref(v_val_1713_);
lean_dec_ref_known(v_val_1712_, 1);
v___x_1714_ = l_Lean_instBEqConstructorVal_beq(v_val_1710_, v_val_1713_);
lean_dec_ref(v_val_1713_);
lean_dec_ref(v_val_1710_);
if (v___x_1714_ == 0)
{
uint8_t v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v_tag_1720_; 
lean_dec(v_r_1695_);
v___x_1715_ = 1;
v___x_1716_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___closed__1));
v___x_1717_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_1693_, v___x_1715_);
v___x_1718_ = lean_string_append(v___x_1716_, v___x_1717_);
lean_dec_ref(v___x_1717_);
v___x_1719_ = lean_mk_io_user_error(v___x_1718_);
v_tag_1720_ = 1;
struct lean_results_1 _res = {v___x_1719_, v_tag_1720_};
return _res;
}
else
{
lean_dec(v_k_1693_);
v_init_1688_ = v___x_1703_;
v_x_1689_ = v_r_1695_;
goto _start;
}
}
else
{
lean_dec(v_val_1712_);
lean_dec_ref(v_val_1710_);
lean_dec(v_r_1695_);
goto v___jp_1696_;
}
}
else
{
lean_dec(v___x_1711_);
lean_dec_ref(v_val_1710_);
lean_dec(v_r_1695_);
goto v___jp_1696_;
}
}
else
{
lean_dec(v_val_1709_);
lean_dec(v_r_1695_);
goto v___jp_1696_;
}
}
else
{
lean_dec(v___x_1708_);
lean_dec(v_r_1695_);
goto v___jp_1696_;
}
}
else
{
lean_dec(v_r_1695_);
lean_dec(v_k_1693_);
struct lean_results_1 _res = {v___y_1704_, v___y_1705_};
return _res;
}
v___jp_1696_:
{
lean_object* v___x_1697_; uint8_t v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; uint8_t v_tag_1702_; 
v___x_1697_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___closed__0));
v___x_1698_ = 1;
v___x_1699_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_1693_, v___x_1698_);
v___x_1700_ = lean_string_append(v___x_1697_, v___x_1699_);
lean_dec_ref(v___x_1699_);
v___x_1701_ = lean_mk_io_user_error(v___x_1700_);
v_tag_1702_ = 1;
struct lean_results_1 _res = {v___x_1701_, v_tag_1702_};
return _res;
}
}
else
{
lean_object* v___x_1723_; uint8_t v_tag_1724_; 
v___x_1723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1723_, 0, v_init_1688_);
v_tag_1724_ = 0;
struct lean_results_1 _res = {v___x_1723_, v_tag_1724_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0___boxed(lean_object* v_init_1725_, lean_object* v_x_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
lean_object* v_res_1730_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0(v_init_1725_, v_x_1726_, v___y_1727_, v___y_1728_);
v_res_1730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1730_, 0, _res.v0);
}
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
return v_res_1730_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors(lean_object* v_a_1731_, lean_object* v_a_1732_){
_start:
{
lean_object* v___x_1734_; lean_object* v_postponedConstructors_1735_; lean_object* v___x_1736_; lean_object* v___y_1737_; uint8_t v___y_1738_; 
v___x_1734_ = lean_st_ref_get(v_a_1732_);
v_postponedConstructors_1735_ = lean_ctor_get(v___x_1734_, 3);
lean_inc(v_postponedConstructors_1735_);
lean_dec(v___x_1734_);
v___x_1736_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors_spec__0(v___x_1736_, v_postponedConstructors_1735_, v_a_1731_, v_a_1732_);
v___y_1737_ = _res.v0;
v___y_1738_ = _res.v1;
}
if (v___y_1738_ == 0)
{
uint8_t v_tag_1739_; 
lean_dec(v___y_1737_);
v_tag_1739_ = 0;
struct lean_results_1 _res = {v___x_1736_, v_tag_1739_};
return _res;
}
else
{
uint8_t v_tag_1740_; 
v_tag_1740_ = 1;
struct lean_results_1 _res = {v___y_1737_, v_tag_1740_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors___boxed(lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v_res_1744_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors(v_a_1741_, v_a_1742_);
v_res_1744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1744_, 0, _res.v0);
}
lean_dec(v_a_1742_);
lean_dec_ref(v_a_1741_);
return v_res_1744_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0(lean_object* v_init_1747_, lean_object* v_x_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
if (!lean_is_scalar(v_x_1748_))
{
lean_object* v_k_1752_; lean_object* v_l_1753_; lean_object* v_r_1754_; lean_object* v___x_1762_; lean_object* v___y_1763_; uint8_t v___y_1764_; 
v_k_1752_ = lean_ctor_get(v_x_1748_, 1);
lean_inc(v_k_1752_);
v_l_1753_ = lean_ctor_get(v_x_1748_, 3);
lean_inc(v_l_1753_);
v_r_1754_ = lean_ctor_get(v_x_1748_, 4);
lean_inc(v_r_1754_);
lean_dec_ref_known(v_x_1748_, 5);
v___x_1762_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0(v_init_1747_, v_l_1753_, v___y_1749_, v___y_1750_);
v___y_1763_ = _res.v0;
v___y_1764_ = _res.v1;
}
if (v___y_1764_ == 0)
{
lean_object* v___x_1765_; lean_object* v_env_1766_; lean_object* v___x_1767_; 
lean_dec(v___y_1763_);
v___x_1765_ = lean_st_ref_get(v___y_1750_);
v_env_1766_ = lean_ctor_get(v___x_1765_, 0);
lean_inc_ref(v_env_1766_);
lean_dec(v___x_1765_);
v___x_1767_ = lean_environment_find(v_env_1766_, v_k_1752_);
lean_dec_ref(v_env_1766_);
if (lean_obj_tag(v___x_1767_) == 1)
{
lean_object* v_val_1768_; 
v_val_1768_ = lean_ctor_get(v___x_1767_, 0);
lean_inc(v_val_1768_);
lean_dec_ref_known(v___x_1767_, 1);
if (lean_obj_tag(v_val_1768_) == 7)
{
lean_object* v_val_1769_; lean_object* v___x_1770_; 
v_val_1769_ = lean_ctor_get(v_val_1768_, 0);
lean_inc_ref(v_val_1769_);
lean_dec_ref_known(v_val_1768_, 1);
v___x_1770_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__1___redArg(v___y_1749_, v_k_1752_);
if (lean_obj_tag(v___x_1770_) == 1)
{
lean_object* v_val_1771_; 
v_val_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc(v_val_1771_);
lean_dec_ref_known(v___x_1770_, 1);
if (lean_obj_tag(v_val_1771_) == 7)
{
lean_object* v_val_1772_; uint8_t v___x_1773_; 
v_val_1772_ = lean_ctor_get(v_val_1771_, 0);
lean_inc_ref(v_val_1772_);
lean_dec_ref_known(v_val_1771_, 1);
v___x_1773_ = l_Lean_instBEqRecursorVal_beq(v_val_1769_, v_val_1772_);
lean_dec_ref(v_val_1772_);
lean_dec_ref(v_val_1769_);
if (v___x_1773_ == 0)
{
uint8_t v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v_tag_1779_; 
lean_dec(v_r_1754_);
v___x_1774_ = 1;
v___x_1775_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___closed__1));
v___x_1776_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_1752_, v___x_1774_);
v___x_1777_ = lean_string_append(v___x_1775_, v___x_1776_);
lean_dec_ref(v___x_1776_);
v___x_1778_ = lean_mk_io_user_error(v___x_1777_);
v_tag_1779_ = 1;
struct lean_results_1 _res = {v___x_1778_, v_tag_1779_};
return _res;
}
else
{
lean_dec(v_k_1752_);
v_init_1747_ = v___x_1762_;
v_x_1748_ = v_r_1754_;
goto _start;
}
}
else
{
lean_dec(v_val_1771_);
lean_dec_ref(v_val_1769_);
lean_dec(v_r_1754_);
goto v___jp_1755_;
}
}
else
{
lean_dec(v___x_1770_);
lean_dec_ref(v_val_1769_);
lean_dec(v_r_1754_);
goto v___jp_1755_;
}
}
else
{
lean_dec(v_val_1768_);
lean_dec(v_r_1754_);
goto v___jp_1755_;
}
}
else
{
lean_dec(v___x_1767_);
lean_dec(v_r_1754_);
goto v___jp_1755_;
}
}
else
{
lean_dec(v_r_1754_);
lean_dec(v_k_1752_);
struct lean_results_1 _res = {v___y_1763_, v___y_1764_};
return _res;
}
v___jp_1755_:
{
lean_object* v___x_1756_; uint8_t v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; uint8_t v_tag_1761_; 
v___x_1756_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___closed__0));
v___x_1757_ = 1;
v___x_1758_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_1752_, v___x_1757_);
v___x_1759_ = lean_string_append(v___x_1756_, v___x_1758_);
lean_dec_ref(v___x_1758_);
v___x_1760_ = lean_mk_io_user_error(v___x_1759_);
v_tag_1761_ = 1;
struct lean_results_1 _res = {v___x_1760_, v_tag_1761_};
return _res;
}
}
else
{
lean_object* v___x_1782_; uint8_t v_tag_1783_; 
v___x_1782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1782_, 0, v_init_1747_);
v_tag_1783_ = 0;
struct lean_results_1 _res = {v___x_1782_, v_tag_1783_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0___boxed(lean_object* v_init_1784_, lean_object* v_x_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
lean_object* v_res_1789_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0(v_init_1784_, v_x_1785_, v___y_1786_, v___y_1787_);
v_res_1789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1789_, 0, _res.v0);
}
lean_dec(v___y_1787_);
lean_dec_ref(v___y_1786_);
return v_res_1789_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors(lean_object* v_a_1790_, lean_object* v_a_1791_){
_start:
{
lean_object* v___x_1793_; lean_object* v_postponedRecursors_1794_; lean_object* v___x_1795_; lean_object* v___y_1796_; uint8_t v___y_1797_; 
v___x_1793_ = lean_st_ref_get(v_a_1791_);
v_postponedRecursors_1794_ = lean_ctor_get(v___x_1793_, 4);
lean_inc(v_postponedRecursors_1794_);
lean_dec(v___x_1793_);
v___x_1795_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors_spec__0(v___x_1795_, v_postponedRecursors_1794_, v_a_1790_, v_a_1791_);
v___y_1796_ = _res.v0;
v___y_1797_ = _res.v1;
}
if (v___y_1797_ == 0)
{
uint8_t v_tag_1798_; 
lean_dec(v___y_1796_);
v_tag_1798_ = 0;
struct lean_results_1 _res = {v___x_1795_, v_tag_1798_};
return _res;
}
else
{
uint8_t v_tag_1799_; 
v_tag_1799_ = 1;
struct lean_results_1 _res = {v___y_1796_, v_tag_1799_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors___boxed(lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_){
_start:
{
lean_object* v_res_1803_; 
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors(v_a_1800_, v_a_1801_);
v_res_1803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1803_, 0, _res.v0);
}
lean_dec(v_a_1801_);
lean_dec_ref(v_a_1800_);
return v_res_1803_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Kernel_Environment_replay_spec__2(lean_object* v_x_1804_, lean_object* v_x_1805_){
_start:
{
if (!lean_is_scalar(v_x_1805_))
{
lean_object* v_key_1806_; lean_object* v_tail_1807_; lean_object* v___x_1808_; 
v_key_1806_ = lean_ctor_get(v_x_1805_, 0);
lean_inc(v_key_1806_);
v_tail_1807_ = lean_ctor_get(v_x_1805_, 2);
lean_inc(v_tail_1807_);
lean_dec_ref_known(v_x_1805_, 3);
v___x_1808_ = l_Lean_NameSet_insert(v_x_1804_, v_key_1806_);
v_x_1804_ = v___x_1808_;
v_x_1805_ = v_tail_1807_;
goto _start;
}
else
{
return v_x_1804_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__3(lean_object* v_as_1810_, size_t v_i_1811_, size_t v_stop_1812_, lean_object* v_b_1813_){
_start:
{
uint8_t v___x_1814_; 
v___x_1814_ = lean_usize_dec_eq(v_i_1811_, v_stop_1812_);
if (v___x_1814_ == 0)
{
lean_object* v___x_1815_; lean_object* v___x_1816_; size_t v___x_1817_; size_t v___x_1818_; 
v___x_1815_ = lean_array_uget_borrowed(v_as_1810_, v_i_1811_);
lean_inc(v___x_1815_);
v___x_1816_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Kernel_Environment_replay_spec__2(v_b_1813_, v___x_1815_);
v___x_1817_ = ((size_t)1ULL);
v___x_1818_ = lean_usize_add(v_i_1811_, v___x_1817_);
v_i_1811_ = v___x_1818_;
v_b_1813_ = v___x_1816_;
goto _start;
}
else
{
return v_b_1813_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__3___boxed(lean_object* v_as_1820_, lean_object* v_i_1821_, lean_object* v_stop_1822_, lean_object* v_b_1823_){
_start:
{
size_t v_i_boxed_1824_; size_t v_stop_boxed_1825_; lean_object* v_res_1826_; 
v_i_boxed_1824_ = lean_unbox_usize(v_i_1821_);
lean_dec(v_i_1821_);
v_stop_boxed_1825_ = lean_unbox_usize(v_stop_1822_);
lean_dec(v_stop_1822_);
v_res_1826_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__3(v_as_1820_, v_i_boxed_1824_, v_stop_boxed_1825_, v_b_1823_);
lean_dec_ref(v_as_1820_);
return v_res_1826_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg(lean_object* v_as_x27_1829_, lean_object* v_b_1830_){
_start:
{
if (!lean_is_scalar(v_as_x27_1829_))
{
lean_object* v_head_1833_; lean_object* v_tail_1834_; lean_object* v_fst_1835_; lean_object* v_snd_1836_; lean_object* v___x_1837_; uint8_t v___x_1838_; 
v_head_1833_ = lean_ctor_get(v_as_x27_1829_, 0);
v_tail_1834_ = lean_ctor_get(v_as_x27_1829_, 1);
v_fst_1835_ = lean_ctor_get(v_head_1833_, 0);
v_snd_1836_ = lean_ctor_get(v_head_1833_, 1);
v___x_1837_ = l_Lean_ConstantInfo_name(v_snd_1836_);
v___x_1838_ = lean_name_eq(v_fst_1835_, v___x_1837_);
if (v___x_1838_ == 0)
{
lean_object* v___x_1839_; uint8_t v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; uint8_t v_tag_1850_; 
v___x_1839_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___closed__0));
v___x_1840_ = 1;
v___x_1841_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1837_, v___x_1840_);
v___x_1842_ = lean_string_append(v___x_1839_, v___x_1841_);
lean_dec_ref(v___x_1841_);
v___x_1843_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___closed__1));
v___x_1844_ = lean_string_append(v___x_1842_, v___x_1843_);
lean_inc(v_fst_1835_);
v___x_1845_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_1835_, v___x_1840_);
v___x_1846_ = lean_string_append(v___x_1844_, v___x_1845_);
lean_dec_ref(v___x_1845_);
v___x_1847_ = ((lean_object*)(l_List_mapM_loop___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant_spec__8___redArg___closed__0));
v___x_1848_ = lean_string_append(v___x_1846_, v___x_1847_);
v___x_1849_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1848_);
v_tag_1850_ = 1;
struct lean_results_1 _res = {v___x_1849_, v_tag_1850_};
return _res;
}
else
{
lean_object* v___x_1851_; 
lean_dec(v___x_1837_);
v___x_1851_ = lean_box(0);
v_as_x27_1829_ = v_tail_1834_;
v_b_1830_ = v___x_1851_;
goto _start;
}
}
else
{
uint8_t v_tag_1832_; 
v_tag_1832_ = 0;
struct lean_results_1 _res = {v_b_1830_, v_tag_1832_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg___boxed(lean_object* v_as_x27_1854_, lean_object* v_b_1855_, lean_object* v___y_1856_){
_start:
{
lean_object* v_res_1857_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg(v_as_x27_1854_, v_b_1855_);
v_res_1857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1857_, 0, _res.v0);
}
lean_dec(v_as_x27_1854_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Kernel_Environment_replay_spec__4(lean_object* v_x_1858_, lean_object* v_x_1859_){
_start:
{
if (!lean_is_scalar(v_x_1859_))
{
lean_object* v_key_1860_; lean_object* v_value_1861_; lean_object* v_tail_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; 
v_key_1860_ = lean_ctor_get(v_x_1859_, 0);
v_value_1861_ = lean_ctor_get(v_x_1859_, 1);
v_tail_1862_ = lean_ctor_get(v_x_1859_, 2);
v___x_1863_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Kernel_Environment_replay_spec__4(v_x_1858_, v_tail_1862_);
lean_inc(v_value_1861_);
lean_inc(v_key_1860_);
v___x_1864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1864_, 0, v_key_1860_);
lean_ctor_set(v___x_1864_, 1, v_value_1861_);
v___x_1865_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1864_);
lean_ctor_set(v___x_1865_, 1, v___x_1863_);
return v___x_1865_;
}
else
{
lean_inc(v_x_1858_);
return v_x_1858_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Kernel_Environment_replay_spec__4___boxed(lean_object* v_x_1866_, lean_object* v_x_1867_){
_start:
{
lean_object* v_res_1868_; 
v_res_1868_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Kernel_Environment_replay_spec__4(v_x_1866_, v_x_1867_);
lean_dec(v_x_1867_);
lean_dec(v_x_1866_);
return v_res_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__5(lean_object* v_as_1869_, size_t v_i_1870_, size_t v_stop_1871_, lean_object* v_b_1872_){
_start:
{
uint8_t v___x_1873_; 
v___x_1873_ = lean_usize_dec_eq(v_i_1870_, v_stop_1871_);
if (v___x_1873_ == 0)
{
size_t v___x_1874_; size_t v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; 
v___x_1874_ = ((size_t)1ULL);
v___x_1875_ = lean_usize_sub(v_i_1870_, v___x_1874_);
v___x_1876_ = lean_array_uget_borrowed(v_as_1869_, v___x_1875_);
v___x_1877_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Kernel_Environment_replay_spec__4(v_b_1872_, v___x_1876_);
lean_dec(v_b_1872_);
v_i_1870_ = v___x_1875_;
v_b_1872_ = v___x_1877_;
goto _start;
}
else
{
return v_b_1872_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__5___boxed(lean_object* v_as_1879_, lean_object* v_i_1880_, lean_object* v_stop_1881_, lean_object* v_b_1882_){
_start:
{
size_t v_i_boxed_1883_; size_t v_stop_boxed_1884_; lean_object* v_res_1885_; 
v_i_boxed_1883_ = lean_unbox_usize(v_i_1880_);
lean_dec(v_i_1880_);
v_stop_boxed_1884_ = lean_unbox_usize(v_stop_1881_);
lean_dec(v_stop_1881_);
v_res_1885_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__5(v_as_1879_, v_i_boxed_1883_, v_stop_boxed_1884_, v_b_1882_);
lean_dec_ref(v_as_1879_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__3(lean_object* v_as_1886_, size_t v_i_1887_, size_t v_stop_1888_, lean_object* v_b_1889_){
_start:
{
uint8_t v___x_1890_; 
v___x_1890_ = lean_usize_dec_eq(v_i_1887_, v_stop_1888_);
if (v___x_1890_ == 0)
{
lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; size_t v___x_1894_; size_t v___x_1895_; 
v___x_1891_ = lean_array_uget_borrowed(v_as_1886_, v_i_1887_);
v___x_1892_ = l_Std_DHashMap_Internal_AssocList_length___redArg(v___x_1891_);
v___x_1893_ = lean_nat_add(v_b_1889_, v___x_1892_);
lean_dec(v___x_1892_);
lean_dec(v_b_1889_);
v___x_1894_ = ((size_t)1ULL);
v___x_1895_ = lean_usize_add(v_i_1887_, v___x_1894_);
v_i_1887_ = v___x_1895_;
v_b_1889_ = v___x_1893_;
goto _start;
}
else
{
return v_b_1889_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__3___boxed(lean_object* v_as_1897_, lean_object* v_i_1898_, lean_object* v_stop_1899_, lean_object* v_b_1900_){
_start:
{
size_t v_i_boxed_1901_; size_t v_stop_boxed_1902_; lean_object* v_res_1903_; 
v_i_boxed_1901_ = lean_unbox_usize(v_i_1898_);
lean_dec(v_i_1898_);
v_stop_boxed_1902_ = lean_unbox_usize(v_stop_1899_);
lean_dec(v_stop_1899_);
v_res_1903_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__3(v_as_1897_, v_i_boxed_1901_, v_stop_boxed_1902_, v_b_1900_);
lean_dec_ref(v_as_1897_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filter_go___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__1(lean_object* v_acc_1904_, lean_object* v_a_1905_){
_start:
{
if (!lean_is_scalar(v_a_1905_))
{
lean_object* v_key_1906_; lean_object* v_value_1907_; lean_object* v_tail_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1920_; 
v_key_1906_ = lean_ctor_get(v_a_1905_, 0);
v_value_1907_ = lean_ctor_get(v_a_1905_, 1);
v_tail_1908_ = lean_ctor_get(v_a_1905_, 2);
v_isSharedCheck_1920_ = !lean_is_exclusive(v_a_1905_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1910_ = v_a_1905_;
v_isShared_1911_ = v_isSharedCheck_1920_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_tail_1908_);
lean_inc(v_value_1907_);
lean_inc(v_key_1906_);
lean_dec(v_a_1905_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1920_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
uint8_t v___x_1912_; 
v___x_1912_ = l_Lean_ConstantInfo_isUnsafe(v_value_1907_);
if (v___x_1912_ == 0)
{
uint8_t v___x_1913_; 
v___x_1913_ = l_Lean_ConstantInfo_isPartial(v_value_1907_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1915_; 
if (v_isShared_1911_ == 0)
{
lean_ctor_set(v___x_1910_, 2, v_acc_1904_);
v___x_1915_ = v___x_1910_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v_key_1906_);
lean_ctor_set(v_reuseFailAlloc_1917_, 1, v_value_1907_);
lean_ctor_set(v_reuseFailAlloc_1917_, 2, v_acc_1904_);
v___x_1915_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
v_acc_1904_ = v___x_1915_;
v_a_1905_ = v_tail_1908_;
goto _start;
}
}
else
{
lean_del_object(v___x_1910_);
lean_dec(v_value_1907_);
lean_dec(v_key_1906_);
v_a_1905_ = v_tail_1908_;
goto _start;
}
}
else
{
lean_del_object(v___x_1910_);
lean_dec(v_value_1907_);
lean_dec(v_key_1906_);
v_a_1905_ = v_tail_1908_;
goto _start;
}
}
}
else
{
return v_acc_1904_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__2(size_t v_sz_1921_, size_t v_i_1922_, lean_object* v_bs_1923_){
_start:
{
uint8_t v___x_1924_; 
v___x_1924_ = lean_usize_dec_lt(v_i_1922_, v_sz_1921_);
if (v___x_1924_ == 0)
{
return v_bs_1923_;
}
else
{
lean_object* v_v_1925_; lean_object* v___x_1926_; lean_object* v_bs_x27_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; size_t v___x_1930_; size_t v___x_1931_; lean_object* v___x_1932_; 
v_v_1925_ = lean_array_uget(v_bs_1923_, v_i_1922_);
v___x_1926_ = lean_unsigned_to_nat(0u);
v_bs_x27_1927_ = lean_array_uset(v_bs_1923_, v_i_1922_, v___x_1926_);
v___x_1928_ = lean_box(0);
v___x_1929_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filter_go___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__1(v___x_1928_, v_v_1925_);
v___x_1930_ = ((size_t)1ULL);
v___x_1931_ = lean_usize_add(v_i_1922_, v___x_1930_);
v___x_1932_ = lean_array_uset(v_bs_x27_1927_, v_i_1922_, v___x_1929_);
v_i_1922_ = v___x_1931_;
v_bs_1923_ = v___x_1932_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__2___boxed(lean_object* v_sz_1934_, lean_object* v_i_1935_, lean_object* v_bs_1936_){
_start:
{
size_t v_sz_boxed_1937_; size_t v_i_boxed_1938_; lean_object* v_res_1939_; 
v_sz_boxed_1937_ = lean_unbox_usize(v_sz_1934_);
lean_dec(v_sz_1934_);
v_i_boxed_1938_ = lean_unbox_usize(v_i_1935_);
lean_dec(v_i_1935_);
v_res_1939_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__2(v_sz_boxed_1937_, v_i_boxed_1938_, v_bs_1936_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1(lean_object* v_m_1940_){
_start:
{
lean_object* v_buckets_1941_; lean_object* v___x_1943_; uint8_t v_isShared_1944_; uint8_t v_isSharedCheck_1959_; 
v_buckets_1941_ = lean_ctor_get(v_m_1940_, 1);
v_isSharedCheck_1959_ = !lean_is_exclusive(v_m_1940_);
if (v_isSharedCheck_1959_ == 0)
{
lean_object* v_unused_1960_; 
v_unused_1960_ = lean_ctor_get(v_m_1940_, 0);
lean_dec(v_unused_1960_);
v___x_1943_ = v_m_1940_;
v_isShared_1944_ = v_isSharedCheck_1959_;
goto v_resetjp_1942_;
}
else
{
lean_inc(v_buckets_1941_);
lean_dec(v_m_1940_);
v___x_1943_ = lean_box(0);
v_isShared_1944_ = v_isSharedCheck_1959_;
goto v_resetjp_1942_;
}
v_resetjp_1942_:
{
size_t v_sz_1945_; size_t v___x_1946_; lean_object* v_newBuckets_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; uint8_t v___x_1950_; 
v_sz_1945_ = lean_array_size(v_buckets_1941_);
v___x_1946_ = ((size_t)0ULL);
v_newBuckets_1947_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__2(v_sz_1945_, v___x_1946_, v_buckets_1941_);
v___x_1948_ = lean_unsigned_to_nat(0u);
v___x_1949_ = lean_array_get_size(v_newBuckets_1947_);
v___x_1950_ = lean_nat_dec_lt(v___x_1948_, v___x_1949_);
if (v___x_1950_ == 0)
{
lean_object* v___x_1952_; 
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 1, v_newBuckets_1947_);
lean_ctor_set(v___x_1943_, 0, v___x_1948_);
v___x_1952_ = v___x_1943_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v___x_1948_);
lean_ctor_set(v_reuseFailAlloc_1953_, 1, v_newBuckets_1947_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
else
{
size_t v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1957_; 
v___x_1954_ = lean_usize_of_nat(v___x_1949_);
v___x_1955_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1_spec__3(v_newBuckets_1947_, v___x_1946_, v___x_1954_, v___x_1948_);
if (v_isShared_1944_ == 0)
{
lean_ctor_set(v___x_1943_, 1, v_newBuckets_1947_);
lean_ctor_set(v___x_1943_, 0, v___x_1955_);
v___x_1957_ = v___x_1943_;
goto v_reusejp_1956_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v___x_1955_);
lean_ctor_set(v_reuseFailAlloc_1958_, 1, v_newBuckets_1947_);
v___x_1957_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1956_;
}
v_reusejp_1956_:
{
return v___x_1957_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Kernel_Environment_replay(lean_object* v_newConstants_1972_, lean_object* v_env_1973_){
_start:
{
lean_object* v___y_1976_; lean_object* v___y_1977_; lean_object* v___y_1978_; lean_object* v___y_1979_; lean_object* v___y_2007_; lean_object* v_buckets_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; uint8_t v___x_2025_; 
v_buckets_2021_ = lean_ctor_get(v_newConstants_1972_, 1);
v___x_2022_ = lean_box(0);
v___x_2023_ = lean_array_get_size(v_buckets_2021_);
v___x_2024_ = lean_unsigned_to_nat(0u);
v___x_2025_ = lean_nat_dec_lt(v___x_2024_, v___x_2023_);
if (v___x_2025_ == 0)
{
v___y_2007_ = v___x_2022_;
goto v___jp_2006_;
}
else
{
size_t v___x_2026_; size_t v___x_2027_; lean_object* v___x_2028_; 
v___x_2026_ = lean_usize_of_nat(v___x_2023_);
v___x_2027_ = ((size_t)0ULL);
v___x_2028_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__5(v_buckets_2021_, v___x_2026_, v___x_2027_, v___x_2022_);
v___y_2007_ = v___x_2028_;
goto v___jp_2006_;
}
v___jp_1975_:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___y_1983_; uint8_t v___y_1984_; 
v___x_1980_ = ((lean_object*)(l_Lean_Kernel_Environment_replay___closed__1));
lean_inc_n(v___y_1978_, 2);
lean_inc(v___y_1979_);
v___x_1981_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1981_, 0, v_env_1973_);
lean_ctor_set(v___x_1981_, 1, v___y_1979_);
lean_ctor_set(v___x_1981_, 2, v___y_1978_);
lean_ctor_set(v___x_1981_, 3, v___y_1978_);
lean_ctor_set(v___x_1981_, 4, v___y_1978_);
v___x_1982_ = lean_st_mk_ref(v___x_1981_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant(v___x_1980_, v___y_1977_, v___x_1982_);
v___y_1983_ = _res.v0;
v___y_1984_ = _res.v1;
}
if (v___y_1984_ == 0)
{
lean_object* v___x_1985_; lean_object* v___y_1986_; uint8_t v___y_1987_; 
lean_dec(v___y_1983_);
v___x_1985_ = ((lean_object*)(l_Lean_Kernel_Environment_replay___closed__3));
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant(v___x_1985_, v___y_1977_, v___x_1982_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
if (v___y_1987_ == 0)
{
lean_object* v___x_1988_; lean_object* v___y_1989_; uint8_t v___y_1990_; 
lean_dec(v___y_1986_);
v___x_1988_ = ((lean_object*)(l_Lean_Kernel_Environment_replay___closed__6));
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstant(v___x_1988_, v___y_1977_, v___x_1982_);
v___y_1989_ = _res.v0;
v___y_1990_ = _res.v1;
}
if (v___y_1990_ == 0)
{
lean_object* v___y_1991_; uint8_t v___y_1992_; 
lean_dec(v___y_1989_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Replay_0__Lean_Kernel_Environment_Replay_replayConstants_spec__17(v___y_1976_, v___y_1979_, v___y_1977_, v___x_1982_);
v___y_1991_ = _res.v0;
v___y_1992_ = _res.v1;
}
if (v___y_1992_ == 0)
{
lean_object* v___y_1993_; uint8_t v___y_1994_; 
lean_dec(v___y_1991_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedConstructors(v___y_1977_, v___x_1982_);
v___y_1993_ = _res.v0;
v___y_1994_ = _res.v1;
}
if (v___y_1994_ == 0)
{
lean_object* v___y_1995_; uint8_t v___y_1996_; 
lean_dec(v___y_1993_);
{
struct lean_results_1 _res = l___private_Lean_Replay_0__Lean_Kernel_Environment_Replay_checkPostponedRecursors(v___y_1977_, v___x_1982_);
v___y_1995_ = _res.v0;
v___y_1996_ = _res.v1;
}
lean_dec_ref(v___y_1977_);
if (v___y_1996_ == 0)
{
lean_object* v___x_1997_; lean_object* v_env_1998_; uint8_t v_tag_1999_; 
lean_dec(v___y_1995_);
v___x_1997_ = lean_st_ref_get(v___x_1982_);
lean_dec(v___x_1982_);
v_env_1998_ = lean_ctor_get(v___x_1997_, 0);
lean_inc_ref(v_env_1998_);
lean_dec(v___x_1997_);
v_tag_1999_ = 0;
struct lean_results_1 _res = {v_env_1998_, v_tag_1999_};
return _res;
}
else
{
uint8_t v_tag_2000_; 
lean_dec(v___x_1982_);
v_tag_2000_ = 1;
struct lean_results_1 _res = {v___y_1995_, v_tag_2000_};
return _res;
}
}
else
{
uint8_t v_tag_2001_; 
lean_dec(v___x_1982_);
lean_dec_ref(v___y_1977_);
v_tag_2001_ = 1;
struct lean_results_1 _res = {v___y_1993_, v_tag_2001_};
return _res;
}
}
else
{
uint8_t v_tag_2002_; 
lean_dec(v___x_1982_);
lean_dec_ref(v___y_1977_);
v_tag_2002_ = 1;
struct lean_results_1 _res = {v___y_1991_, v_tag_2002_};
return _res;
}
}
else
{
uint8_t v_tag_2003_; 
lean_dec(v___x_1982_);
lean_dec(v___y_1979_);
lean_dec_ref(v___y_1977_);
v_tag_2003_ = 1;
struct lean_results_1 _res = {v___y_1989_, v_tag_2003_};
return _res;
}
}
else
{
uint8_t v_tag_2004_; 
lean_dec(v___x_1982_);
lean_dec(v___y_1979_);
lean_dec_ref(v___y_1977_);
v_tag_2004_ = 1;
struct lean_results_1 _res = {v___y_1986_, v_tag_2004_};
return _res;
}
}
else
{
uint8_t v_tag_2005_; 
lean_dec(v___x_1982_);
lean_dec(v___y_1979_);
lean_dec_ref(v___y_1977_);
v_tag_2005_ = 1;
struct lean_results_1 _res = {v___y_1983_, v_tag_2005_};
return _res;
}
}
v___jp_2006_:
{
lean_object* v___x_2008_; lean_object* v___y_2009_; uint8_t v___y_2010_; 
v___x_2008_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg(v___y_2007_, v___x_2008_);
v___y_2009_ = _res.v0;
v___y_2010_ = _res.v1;
}
lean_dec(v___y_2007_);
if (v___y_2010_ == 0)
{
lean_object* v___x_2011_; lean_object* v_buckets_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; uint8_t v___x_2016_; 
lean_dec(v___y_2009_);
v___x_2011_ = l_Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_Kernel_Environment_replay_spec__1(v_newConstants_1972_);
v_buckets_2012_ = lean_ctor_get(v___x_2011_, 1);
v___x_2013_ = l_Lean_NameSet_empty;
v___x_2014_ = lean_unsigned_to_nat(0u);
v___x_2015_ = lean_array_get_size(v_buckets_2012_);
v___x_2016_ = lean_nat_dec_lt(v___x_2014_, v___x_2015_);
if (v___x_2016_ == 0)
{
v___y_1976_ = v___x_2008_;
v___y_1977_ = v___x_2011_;
v___y_1978_ = v___x_2013_;
v___y_1979_ = v___x_2013_;
goto v___jp_1975_;
}
else
{
size_t v___x_2017_; size_t v___x_2018_; lean_object* v___x_2019_; 
v___x_2017_ = ((size_t)0ULL);
v___x_2018_ = lean_usize_of_nat(v___x_2015_);
v___x_2019_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Kernel_Environment_replay_spec__3(v_buckets_2012_, v___x_2017_, v___x_2018_, v___x_2013_);
v___y_1976_ = v___x_2008_;
v___y_1977_ = v___x_2011_;
v___y_1978_ = v___x_2013_;
v___y_1979_ = v___x_2019_;
goto v___jp_1975_;
}
}
else
{
uint8_t v_tag_2020_; 
lean_dec_ref(v_env_1973_);
lean_dec_ref(v_newConstants_1972_);
v_tag_2020_ = 1;
struct lean_results_1 _res = {v___y_2009_, v_tag_2020_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Kernel_Environment_replay___boxed(lean_object* v_newConstants_2029_, lean_object* v_env_2030_, lean_object* v_a_2031_){
_start:
{
lean_object* v_res_2032_; 
{
struct lean_results_1 _res = l_Lean_Kernel_Environment_replay(v_newConstants_2029_, v_env_2030_);
v_res_2032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2032_, 0, _res.v0);
}
return v_res_2032_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0(lean_object* v_as_2033_, lean_object* v_as_x27_2034_, lean_object* v_b_2035_, lean_object* v_a_2036_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___redArg(v_as_x27_2034_, v_b_2035_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0___boxed(lean_object* v_as_2040_, lean_object* v_as_x27_2041_, lean_object* v_b_2042_, lean_object* v_a_2043_, lean_object* v___y_2044_){
_start:
{
lean_object* v_res_2045_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Kernel_Environment_replay_spec__0(v_as_2040_, v_as_x27_2041_, v_b_2042_, v_a_2043_);
v_res_2045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2045_, 0, _res.v0);
}
lean_dec(v_as_x27_2041_);
lean_dec(v_as_2040_);
return v_res_2045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Environment_replay(lean_object* v_newConstants_2046_, lean_object* v_env_2047_){
_start:
{
lean_object* v___x_2049_; lean_object* v___y_2050_; uint8_t v___y_2051_; 
v___x_2049_ = lean_elab_environment_to_kernel_env(v_env_2047_);
{
struct lean_results_1 _res = l_Lean_Kernel_Environment_replay(v_newConstants_2046_, v___x_2049_);
v___y_2050_ = _res.v0;
v___y_2051_ = _res.v1;
}
if (v___y_2051_ == 0)
{
lean_object* v___x_2052_; uint8_t v_tag_2053_; 
v___x_2052_ = l_Lean_Environment_ofKernelEnv(v___y_2050_);
v_tag_2053_ = 0;
struct lean_results_1 _res = {v___x_2052_, v_tag_2053_};
return _res;
}
else
{
uint8_t v_tag_2054_; 
v_tag_2054_ = 1;
struct lean_results_1 _res = {v___y_2050_, v_tag_2054_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Environment_replay___boxed(lean_object* v_newConstants_2055_, lean_object* v_env_2056_, lean_object* v_a_2057_){
_start:
{
lean_object* v_res_2058_; 
{
struct lean_results_1 _res = l_Lean_Environment_replay(v_newConstants_2055_, v_env_2056_);
v_res_2058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2058_, 0, _res.v0);
}
lean_dec_ref(v_env_2056_);
return v_res_2058_;
}
}
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_FoldConsts(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Replay(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_FoldConsts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Replay(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_CoreM(uint8_t builtin);
lean_object* initialize_Lean_AddDecl(uint8_t builtin);
lean_object* initialize_Lean_Util_FoldConsts(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Replay(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_FoldConsts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Replay(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Replay(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Replay(builtin);
}
#ifdef __cplusplus
}
#endif
