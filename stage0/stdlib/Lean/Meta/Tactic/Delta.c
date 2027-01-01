// Lean compiler output
// Module: Lean.Meta.Tactic.Delta
// Imports: public import Lean.Meta.Tactic.Replace import Lean.Meta.Transform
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
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_name(lean_object*);
uint8_t l_Lean_ConstantInfo_hasValue(lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Core_instantiateValueLevelParams(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_betaRev(lean_object*, lean_object*, uint8_t, uint8_t);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* lean_st_ref_take(lean_object*);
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
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_changeLocalDecl(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_change(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_delta_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_delta_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_delta_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_delta_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_delta_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_deltaExpand___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_deltaExpand___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_deltaExpand___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_deltaExpand___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__0;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__1;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_deltaExpand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_deltaExpand___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_deltaExpand___closed__0 = (const lean_object*)&l_Lean_Meta_deltaExpand___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_deltaExpand(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_deltaExpand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_deltaTarget___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_deltaTarget___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_deltaTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "delta"};
static const lean_object* l_Lean_MVarId_deltaTarget___closed__0 = (const lean_object*)&l_Lean_MVarId_deltaTarget___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_deltaTarget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_deltaTarget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 170, 171, 73, 211, 254, 35, 39)}};
static const lean_object* l_Lean_MVarId_deltaTarget___closed__1 = (const lean_object*)&l_Lean_MVarId_deltaTarget___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_deltaTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_deltaTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_deltaLocalDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_deltaLocalDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_deltaLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_deltaLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_delta_x3f(lean_object* v_e_3_, lean_object* v_p_4_, uint8_t v_allowOpaque_5_, lean_object* v_a_6_, lean_object* v_a_7_){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = l_Lean_Expr_getAppFn(v_e_3_);
if (lean_ptr_tag(v___x_12_) == 4)
{
lean_object* v_declName_13_; lean_object* v_us_14_; lean_object* v___x_15_; lean_object* v_env_19_; uint8_t v___x_20_; lean_object* v___x_21_; 
v_declName_13_ = lean_ctor_get(v___x_12_, 0);
lean_inc(v_declName_13_);
v_us_14_ = lean_ctor_get(v___x_12_, 1);
lean_inc(v_us_14_);
lean_dec_ref_known(v___x_12_, 2);
v___x_15_ = lean_st_ref_get(v_a_7_);
v_env_19_ = lean_ctor_get(v___x_15_, 0);
lean_inc_ref(v_env_19_);
lean_dec(v___x_15_);
v___x_20_ = 0;
v___x_21_ = l_Lean_Environment_find_x3f(v_env_19_, v_declName_13_, v___x_20_);
lean_dec(v_declName_13_);
lean_dec_ref(v_env_19_);
if (!lean_is_scalar(v___x_21_))
{
lean_object* v_val_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_49_; 
v_val_22_ = lean_ctor_get(v___x_21_, 0);
v_isSharedCheck_49_ = !lean_is_exclusive(v___x_21_);
if (v_isSharedCheck_49_ == 0)
{
v___x_24_ = v___x_21_;
v_isShared_25_ = v_isSharedCheck_49_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_val_22_);
lean_dec(v___x_21_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_49_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_26_; lean_object* v___x_27_; uint8_t v___x_28_; 
v___x_26_ = l_Lean_ConstantInfo_name(v_val_22_);
v___x_27_ = lean_apply_1(v_p_4_, v___x_26_);
v___x_28_ = lean_unbox(v___x_27_);
if (v___x_28_ == 0)
{
lean_del_object(v___x_24_);
lean_dec(v_val_22_);
lean_dec(v_us_14_);
goto v___jp_16_;
}
else
{
uint8_t v___x_29_; 
v___x_29_ = l_Lean_ConstantInfo_hasValue(v_val_22_, v_allowOpaque_5_);
if (v___x_29_ == 0)
{
lean_del_object(v___x_24_);
lean_dec(v_val_22_);
lean_dec(v_us_14_);
goto v___jp_16_;
}
else
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; uint8_t v___x_33_; 
v___x_30_ = l_Lean_ConstantInfo_levelParams(v_val_22_);
v___x_31_ = l_List_lengthTR___redArg(v___x_30_);
lean_dec(v___x_30_);
v___x_32_ = l_List_lengthTR___redArg(v_us_14_);
v___x_33_ = lean_nat_dec_eq(v___x_31_, v___x_32_);
lean_dec(v___x_32_);
lean_dec(v___x_31_);
if (v___x_33_ == 0)
{
lean_del_object(v___x_24_);
lean_dec(v_val_22_);
lean_dec(v_us_14_);
goto v___jp_16_;
}
else
{
lean_object* v___y_34_; uint8_t v___y_35_; 
{
struct lean_results_1 _res = l_Lean_Core_instantiateValueLevelParams(v_val_22_, v_us_14_, v_allowOpaque_5_, v_a_6_, v_a_7_);
v___y_34_ = _res.v0;
v___y_35_ = _res.v1;
}
lean_dec(v_val_22_);
if (v___y_35_ == 0)
{
lean_object* v___y_37_; uint8_t v___x_43_; 
v___x_43_ = l_Lean_Expr_isApp(v_e_3_);
if (v___x_43_ == 0)
{
lean_object* v___x_44_; 
v___x_44_ = ((lean_object*)(l_Lean_Meta_delta_x3f___closed__0));
v___y_37_ = v___x_44_;
goto v___jp_36_;
}
else
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_45_ = l_Lean_Expr_getAppNumArgs(v_e_3_);
v___x_46_ = lean_mk_empty_array_with_capacity(v___x_45_);
lean_dec(v___x_45_);
v___x_47_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_3_, v___x_46_);
v___y_37_ = v___x_47_;
goto v___jp_36_;
}
v___jp_36_:
{
lean_object* v___x_38_; lean_object* v___x_40_; 
v___x_38_ = l_Lean_Expr_betaRev(v___y_34_, v___y_37_, v___x_29_, v___x_20_);
lean_dec_ref(v___y_37_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 0, v___x_38_);
v___x_40_ = v___x_24_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v___x_38_);
v___x_40_ = v_reuseFailAlloc_42_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
uint8_t v_tag_41_; 
v_tag_41_ = 0;
struct lean_results_1 _res = {v___x_40_, v_tag_41_};
return _res;
}
}
}
else
{
uint8_t v_tag_48_; 
lean_del_object(v___x_24_);
v_tag_48_ = 1;
struct lean_results_1 _res = {v___y_34_, v_tag_48_};
return _res;
}
}
}
}
}
}
else
{
lean_dec(v_us_14_);
lean_dec_ref(v_p_4_);
goto v___jp_9_;
}
v___jp_16_:
{
lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_17_ = lean_box(0);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
else
{
lean_dec_ref(v___x_12_);
lean_dec_ref(v_p_4_);
goto v___jp_9_;
}
v___jp_9_:
{
lean_object* v___x_10_; uint8_t v_tag_11_; 
v___x_10_ = lean_box(0);
v_tag_11_ = 0;
struct lean_results_1 _res = {v___x_10_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_delta_x3f___boxed(lean_object* v_e_50_, lean_object* v_p_51_, lean_object* v_allowOpaque_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_){
_start:
{
uint8_t v_allowOpaque_boxed_56_; lean_object* v_res_57_; 
v_allowOpaque_boxed_56_ = lean_unbox(v_allowOpaque_52_);
{
struct lean_results_1 _res = l_Lean_Meta_delta_x3f(v_e_50_, v_p_51_, v_allowOpaque_boxed_56_, v_a_53_, v_a_54_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
lean_dec_ref(v_e_50_);
return v_res_57_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_deltaExpand___lam__0(lean_object* v_p_58_, uint8_t v_allowOpaque_59_, lean_object* v_e_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
lean_object* v___y_64_; uint8_t v___y_65_; 
{
struct lean_results_1 _res = l_Lean_Meta_delta_x3f(v_e_60_, v_p_58_, v_allowOpaque_59_, v___y_61_, v___y_62_);
v___y_64_ = _res.v0;
v___y_65_ = _res.v1;
}
if (v___y_65_ == 0)
{
if (!lean_is_scalar(v___y_64_))
{
lean_object* v_val_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_76_; 
v_val_68_ = lean_ctor_get(v___y_64_, 0);
v_isSharedCheck_76_ = !lean_is_exclusive(v___y_64_);
if (v_isSharedCheck_76_ == 0)
{
v___x_70_ = v___y_64_;
v_isShared_71_ = v_isSharedCheck_76_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_val_68_);
lean_dec(v___y_64_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_76_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
lean_object* v___x_73_; 
if (v_isShared_71_ == 0)
{
v___x_73_ = v___x_70_;
goto v_reusejp_72_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v_val_68_);
v___x_73_ = v_reuseFailAlloc_75_;
goto v_reusejp_72_;
}
v_reusejp_72_:
{
uint8_t v_tag_74_; 
v_tag_74_ = 0;
struct lean_results_1 _res = {v___x_73_, v_tag_74_};
return _res;
}
}
}
else
{
lean_object* v___x_66_; uint8_t v_tag_67_; 
v___x_66_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_66_, 0, v___y_64_);
v_tag_67_ = 0;
struct lean_results_1 _res = {v___x_66_, v_tag_67_};
return _res;
}
}
else
{
uint8_t v_tag_77_; 
v_tag_77_ = 1;
struct lean_results_1 _res = {v___y_64_, v_tag_77_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_deltaExpand___lam__0___boxed(lean_object* v_p_78_, lean_object* v_allowOpaque_79_, lean_object* v_e_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
uint8_t v_allowOpaque_boxed_84_; lean_object* v_res_85_; 
v_allowOpaque_boxed_84_ = lean_unbox(v_allowOpaque_79_);
{
struct lean_results_1 _res = l_Lean_Meta_deltaExpand___lam__0(v_p_78_, v_allowOpaque_boxed_84_, v_e_80_, v___y_81_, v___y_82_);
v_res_85_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_85_, 0, _res.v0);
}
lean_dec(v___y_82_);
lean_dec_ref(v___y_81_);
lean_dec_ref(v_e_80_);
return v_res_85_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_deltaExpand___lam__1(lean_object* v_e_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v___x_90_; uint8_t v_tag_91_; 
v___x_90_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_90_, 0, v_e_86_);
v_tag_91_ = 0;
struct lean_results_1 _res = {v___x_90_, v_tag_91_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_deltaExpand___lam__1___boxed(lean_object* v_e_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
{
struct lean_results_1 _res = l_Lean_Meta_deltaExpand___lam__1(v_e_92_, v___y_93_, v___y_94_);
v_res_96_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_96_, 0, _res.v0);
}
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
return v_res_96_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = lean_box(0);
v___x_98_ = l_Lean_interruptExceptionId;
v___x_99_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v___x_97_);
return v___x_99_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_101_; uint8_t v_tag_102_; 
v___x_101_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v_tag_102_ = 1;
struct lean_results_1 _res = {v___x_101_, v_tag_102_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_103_){
_start:
{
lean_object* v_res_104_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg();
v_res_104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_104_, 0, _res.v0);
}
return v_res_104_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = l_Lean_maxRecDepthErrorMessage;
v___x_111_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
return v___x_111_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_112_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__3);
v___x_113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
return v___x_113_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_114_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_115_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_116_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
lean_ctor_set(v___x_116_, 1, v___x_114_);
return v___x_116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_117_){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v_tag_121_; 
v___x_119_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_120_, 0, v_ref_117_);
lean_ctor_set(v___x_120_, 1, v___x_119_);
v_tag_121_ = 1;
struct lean_results_1 _res = {v___x_120_, v_tag_121_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_122_, lean_object* v___y_123_){
_start:
{
lean_object* v_res_124_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_122_);
v_res_124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_124_, 0, _res.v0);
}
return v_res_124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4___redArg(lean_object* v_x_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v___y_131_; lean_object* v___y_135_; uint8_t v___y_136_; uint8_t v___y_137_; uint8_t v___y_138_; lean_object* v___y_139_; lean_object* v___y_140_; uint16_t v___y_141_; lean_object* v_toCold_146_; lean_object* v_currRecDepth_147_; lean_object* v_ref_148_; uint16_t v_optionFlags_149_; uint8_t v_suppressElabErrors_150_; uint8_t v_checkDeprecated_151_; uint8_t v_isRecordingDeps_152_; lean_object* v_maxRecDepth_153_; lean_object* v_cancelTk_x3f_154_; 
v_toCold_146_ = lean_ctor_get(v___y_127_, 0);
v_currRecDepth_147_ = lean_ctor_get(v___y_127_, 1);
v_ref_148_ = lean_ctor_get(v___y_127_, 2);
v_optionFlags_149_ = lean_ctor_get_uint16(v___y_127_, sizeof(void*)*3);
v_suppressElabErrors_150_ = lean_ctor_get_uint8(v___y_127_, sizeof(void*)*3 + 2);
v_checkDeprecated_151_ = lean_ctor_get_uint8(v___y_127_, sizeof(void*)*3 + 3);
v_isRecordingDeps_152_ = lean_ctor_get_uint8(v___y_127_, sizeof(void*)*3 + 4);
v_maxRecDepth_153_ = lean_ctor_get(v_toCold_146_, 3);
v_cancelTk_x3f_154_ = lean_ctor_get(v_toCold_146_, 10);
if (lean_obj_tag(v_cancelTk_x3f_154_) == 1)
{
lean_object* v_val_160_; uint8_t v___x_161_; 
v_val_160_ = lean_ctor_get(v_cancelTk_x3f_154_, 0);
v___x_161_ = l_IO_CancelToken_isSet(v_val_160_);
if (v___x_161_ == 0)
{
goto v___jp_155_;
}
else
{
lean_object* v___y_162_; uint8_t v___y_163_; uint8_t v_tag_164_; 
lean_dec_ref(v_x_125_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg();
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
v_tag_164_ = 1;
struct lean_results_1 _res = {v___y_162_, v_tag_164_};
return _res;
}
}
else
{
goto v___jp_155_;
}
v___jp_130_:
{
if (lean_ptr_tag(v___y_131_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_131_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_131_);
lean_dec_ref(v___y_131_);
return _res;
}
else
{
lean_object* v_a_132_; uint8_t v_tag_133_; 
v_a_132_ = lean_ctor_get(v___y_131_, 0);
lean_inc(v_a_132_);
lean_dec_ref_known(v___y_131_, 1);
v_tag_133_ = 1;
struct lean_results_1 _res = {v_a_132_, v_tag_133_};
return _res;
}
}
v___jp_134_:
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_142_ = lean_unsigned_to_nat(1u);
v___x_143_ = lean_nat_add(v___y_135_, v___x_142_);
lean_inc_ref(v___y_139_);
v___x_144_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_144_, 0, v___y_139_);
lean_ctor_set(v___x_144_, 1, v___x_143_);
lean_ctor_set(v___x_144_, 2, v___y_140_);
lean_ctor_set_uint16(v___x_144_, sizeof(void*)*3, v___y_141_);
lean_ctor_set_uint8(v___x_144_, sizeof(void*)*3 + 2, v___y_137_);
lean_ctor_set_uint8(v___x_144_, sizeof(void*)*3 + 3, v___y_136_);
lean_ctor_set_uint8(v___x_144_, sizeof(void*)*3 + 4, v___y_138_);
lean_inc(v___y_128_);
lean_inc(v___y_126_);
v___x_145_ = lean_apply_4(v_x_125_, v___y_126_, v___x_144_, v___y_128_, lean_box(0));
v___y_131_ = v___x_145_;
goto v___jp_130_;
}
v___jp_155_:
{
lean_object* v___x_156_; uint8_t v___x_157_; 
v___x_156_ = lean_unsigned_to_nat(0u);
v___x_157_ = lean_nat_dec_eq(v_maxRecDepth_153_, v___x_156_);
if (v___x_157_ == 0)
{
uint8_t v___x_158_; 
v___x_158_ = lean_nat_dec_eq(v_currRecDepth_147_, v_maxRecDepth_153_);
if (v___x_158_ == 0)
{
lean_inc(v_ref_148_);
v___y_135_ = v_currRecDepth_147_;
v___y_136_ = v_checkDeprecated_151_;
v___y_137_ = v_suppressElabErrors_150_;
v___y_138_ = v_isRecordingDeps_152_;
v___y_139_ = v_toCold_146_;
v___y_140_ = v_ref_148_;
v___y_141_ = v_optionFlags_149_;
goto v___jp_134_;
}
else
{
lean_object* v___x_159_; 
lean_dec_ref(v_x_125_);
lean_inc(v_ref_148_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_148_);
v___x_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_159_, 0, _res.v0);
}
v___y_131_ = v___x_159_;
goto v___jp_130_;
}
}
else
{
lean_inc(v_ref_148_);
v___y_135_ = v_currRecDepth_147_;
v___y_136_ = v_checkDeprecated_151_;
v___y_137_ = v_suppressElabErrors_150_;
v___y_138_ = v_isRecordingDeps_152_;
v___y_139_ = v_toCold_146_;
v___y_140_ = v_ref_148_;
v___y_141_ = v_optionFlags_149_;
goto v___jp_134_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_){
_start:
{
lean_object* v_res_170_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4___redArg(v_x_165_, v___y_166_, v___y_167_, v___y_168_);
v_res_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_170_, 0, _res.v0);
}
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
lean_dec(v___y_166_);
return v_res_170_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_171_, lean_object* v_x_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
lean_object* v___x_176_; uint8_t v_tag_177_; 
v___x_176_ = lean_apply_1(v_x_172_, lean_box(0));
v_tag_177_ = 0;
struct lean_results_1 _res = {v___x_176_, v_tag_177_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_178_, lean_object* v_x_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__0(v_00_u03b1_178_, v_x_179_, v___y_180_, v___y_181_);
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
return v_res_183_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_184_, lean_object* v_x_185_){
_start:
{
if (!lean_is_scalar(v_x_185_))
{
lean_object* v_key_187_; lean_object* v_tail_188_; uint8_t v___x_189_; 
v_key_187_ = lean_ctor_get(v_x_185_, 0);
v_tail_188_ = lean_ctor_get(v_x_185_, 2);
v___x_189_ = l_Lean_ExprStructEq_beq(v_key_187_, v_a_184_);
if (v___x_189_ == 0)
{
v_x_185_ = v_tail_188_;
goto _start;
}
else
{
return v___x_189_;
}
}
else
{
uint8_t v___x_186_; 
v___x_186_ = 0;
return v___x_186_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object* v_a_191_, lean_object* v_x_192_){
_start:
{
uint8_t v_res_193_; lean_object* v_r_194_; 
v_res_193_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9___redArg(v_a_191_, v_x_192_);
lean_dec(v_x_192_);
lean_dec_ref(v_a_191_);
v_r_194_ = lean_box(v_res_193_);
return v_r_194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_195_, lean_object* v_b_196_, lean_object* v_x_197_){
_start:
{
if (!lean_is_scalar(v_x_197_))
{
lean_object* v_key_198_; lean_object* v_value_199_; lean_object* v_tail_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_212_; 
v_key_198_ = lean_ctor_get(v_x_197_, 0);
v_value_199_ = lean_ctor_get(v_x_197_, 1);
v_tail_200_ = lean_ctor_get(v_x_197_, 2);
v_isSharedCheck_212_ = !lean_is_exclusive(v_x_197_);
if (v_isSharedCheck_212_ == 0)
{
v___x_202_ = v_x_197_;
v_isShared_203_ = v_isSharedCheck_212_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_tail_200_);
lean_inc(v_value_199_);
lean_inc(v_key_198_);
lean_dec(v_x_197_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_212_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
uint8_t v___x_204_; 
v___x_204_ = l_Lean_ExprStructEq_beq(v_key_198_, v_a_195_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_207_; 
v___x_205_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__11___redArg(v_a_195_, v_b_196_, v_tail_200_);
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 2, v___x_205_);
v___x_207_ = v___x_202_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v_key_198_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v_value_199_);
lean_ctor_set(v_reuseFailAlloc_208_, 2, v___x_205_);
v___x_207_ = v_reuseFailAlloc_208_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
return v___x_207_;
}
}
else
{
lean_object* v___x_210_; 
lean_dec(v_value_199_);
lean_dec(v_key_198_);
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 1, v_b_196_);
lean_ctor_set(v___x_202_, 0, v_a_195_);
v___x_210_ = v___x_202_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_a_195_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v_b_196_);
lean_ctor_set(v_reuseFailAlloc_211_, 2, v_tail_200_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
return v___x_210_;
}
}
}
}
else
{
lean_dec(v_b_196_);
lean_dec_ref(v_a_195_);
return v_x_197_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_x_213_, lean_object* v_x_214_){
_start:
{
if (!lean_is_scalar(v_x_214_))
{
lean_object* v_key_215_; lean_object* v_value_216_; lean_object* v_tail_217_; lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_240_; 
v_key_215_ = lean_ctor_get(v_x_214_, 0);
v_value_216_ = lean_ctor_get(v_x_214_, 1);
v_tail_217_ = lean_ctor_get(v_x_214_, 2);
v_isSharedCheck_240_ = !lean_is_exclusive(v_x_214_);
if (v_isSharedCheck_240_ == 0)
{
v___x_219_ = v_x_214_;
v_isShared_220_ = v_isSharedCheck_240_;
goto v_resetjp_218_;
}
else
{
lean_inc(v_tail_217_);
lean_inc(v_value_216_);
lean_inc(v_key_215_);
lean_dec(v_x_214_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_240_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
lean_object* v___x_221_; uint64_t v___x_222_; uint64_t v___x_223_; uint64_t v___x_224_; uint64_t v_fold_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v___x_228_; size_t v___x_229_; size_t v___x_230_; size_t v___x_231_; size_t v___x_232_; size_t v___x_233_; lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_221_ = lean_array_get_size(v_x_213_);
v___x_222_ = l_Lean_ExprStructEq_hash(v_key_215_);
v___x_223_ = 32ULL;
v___x_224_ = lean_uint64_shift_right(v___x_222_, v___x_223_);
v_fold_225_ = lean_uint64_xor(v___x_222_, v___x_224_);
v___x_226_ = 16ULL;
v___x_227_ = lean_uint64_shift_right(v_fold_225_, v___x_226_);
v___x_228_ = lean_uint64_xor(v_fold_225_, v___x_227_);
v___x_229_ = lean_uint64_to_usize(v___x_228_);
v___x_230_ = lean_usize_of_nat(v___x_221_);
v___x_231_ = ((size_t)1ULL);
v___x_232_ = lean_usize_sub(v___x_230_, v___x_231_);
v___x_233_ = lean_usize_land(v___x_229_, v___x_232_);
v___x_234_ = lean_array_uget_borrowed(v_x_213_, v___x_233_);
lean_inc(v___x_234_);
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 2, v___x_234_);
v___x_236_ = v___x_219_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v_key_215_);
lean_ctor_set(v_reuseFailAlloc_239_, 1, v_value_216_);
lean_ctor_set(v_reuseFailAlloc_239_, 2, v___x_234_);
v___x_236_ = v_reuseFailAlloc_239_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_237_; 
v___x_237_ = lean_array_uset(v_x_213_, v___x_233_, v___x_236_);
v_x_213_ = v___x_237_;
v_x_214_ = v_tail_217_;
goto _start;
}
}
}
else
{
return v_x_213_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object* v_i_241_, lean_object* v_source_242_, lean_object* v_target_243_){
_start:
{
lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_244_ = lean_array_get_size(v_source_242_);
v___x_245_ = lean_nat_dec_lt(v_i_241_, v___x_244_);
if (v___x_245_ == 0)
{
lean_dec_ref(v_source_242_);
lean_dec(v_i_241_);
return v_target_243_;
}
else
{
lean_object* v_xs_246_; lean_object* v_es_247_; lean_object* v___x_248_; lean_object* v_source_249_; lean_object* v_target_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v_xs_246_ = lean_ensure_exclusive_array(v_source_242_);
v_es_247_ = lean_array_fget_borrowed(v_xs_246_, v_i_241_);
v___x_248_ = lean_box(0);
v_source_249_ = lean_array_fset_exclusive_no_dec(v_xs_246_, v_i_241_, v___x_248_);
v_target_250_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_243_, v_es_247_);
v___x_251_ = lean_unsigned_to_nat(1u);
v___x_252_ = lean_nat_add(v_i_241_, v___x_251_);
lean_dec(v_i_241_);
v_i_241_ = v___x_252_;
v_source_242_ = v_source_249_;
v_target_243_ = v_target_250_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_254_){
_start:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v_nbuckets_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_255_ = lean_array_get_size(v_data_254_);
v___x_256_ = lean_unsigned_to_nat(2u);
v_nbuckets_257_ = lean_nat_mul(v___x_255_, v___x_256_);
v___x_258_ = lean_unsigned_to_nat(0u);
v___x_259_ = lean_box(0);
v___x_260_ = lean_mk_array(v_nbuckets_257_, v___x_259_);
v___x_261_ = lean_array_propagate_mark(v_data_254_, v___x_260_);
v___x_262_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_258_, v_data_254_, v___x_261_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5___redArg(lean_object* v_m_263_, lean_object* v_a_264_, lean_object* v_b_265_){
_start:
{
lean_object* v_size_266_; lean_object* v_buckets_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_310_; 
v_size_266_ = lean_ctor_get(v_m_263_, 0);
v_buckets_267_ = lean_ctor_get(v_m_263_, 1);
v_isSharedCheck_310_ = !lean_is_exclusive(v_m_263_);
if (v_isSharedCheck_310_ == 0)
{
v___x_269_ = v_m_263_;
v_isShared_270_ = v_isSharedCheck_310_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_buckets_267_);
lean_inc(v_size_266_);
lean_dec(v_m_263_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_310_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_271_; uint64_t v___x_272_; uint64_t v___x_273_; uint64_t v___x_274_; uint64_t v_fold_275_; uint64_t v___x_276_; uint64_t v___x_277_; uint64_t v___x_278_; size_t v___x_279_; size_t v___x_280_; size_t v___x_281_; size_t v___x_282_; size_t v___x_283_; lean_object* v_bkt_284_; uint8_t v___x_285_; 
v___x_271_ = lean_array_get_size(v_buckets_267_);
v___x_272_ = l_Lean_ExprStructEq_hash(v_a_264_);
v___x_273_ = 32ULL;
v___x_274_ = lean_uint64_shift_right(v___x_272_, v___x_273_);
v_fold_275_ = lean_uint64_xor(v___x_272_, v___x_274_);
v___x_276_ = 16ULL;
v___x_277_ = lean_uint64_shift_right(v_fold_275_, v___x_276_);
v___x_278_ = lean_uint64_xor(v_fold_275_, v___x_277_);
v___x_279_ = lean_uint64_to_usize(v___x_278_);
v___x_280_ = lean_usize_of_nat(v___x_271_);
v___x_281_ = ((size_t)1ULL);
v___x_282_ = lean_usize_sub(v___x_280_, v___x_281_);
v___x_283_ = lean_usize_land(v___x_279_, v___x_282_);
v_bkt_284_ = lean_array_uget_borrowed(v_buckets_267_, v___x_283_);
v___x_285_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9___redArg(v_a_264_, v_bkt_284_);
if (v___x_285_ == 0)
{
lean_object* v___x_286_; lean_object* v_size_x27_287_; lean_object* v___x_288_; lean_object* v_buckets_x27_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_286_ = lean_unsigned_to_nat(1u);
v_size_x27_287_ = lean_nat_add(v_size_266_, v___x_286_);
lean_dec(v_size_266_);
lean_inc(v_bkt_284_);
v___x_288_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_288_, 0, v_a_264_);
lean_ctor_set(v___x_288_, 1, v_b_265_);
lean_ctor_set(v___x_288_, 2, v_bkt_284_);
v_buckets_x27_289_ = lean_array_uset(v_buckets_267_, v___x_283_, v___x_288_);
v___x_290_ = lean_unsigned_to_nat(4u);
v___x_291_ = lean_nat_mul(v_size_x27_287_, v___x_290_);
v___x_292_ = lean_unsigned_to_nat(3u);
v___x_293_ = lean_nat_div(v___x_291_, v___x_292_);
lean_dec(v___x_291_);
v___x_294_ = lean_array_get_size(v_buckets_x27_289_);
v___x_295_ = lean_nat_dec_le(v___x_293_, v___x_294_);
lean_dec(v___x_293_);
if (v___x_295_ == 0)
{
lean_object* v_val_296_; lean_object* v___x_298_; 
v_val_296_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_289_);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 1, v_val_296_);
lean_ctor_set(v___x_269_, 0, v_size_x27_287_);
v___x_298_ = v___x_269_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_size_x27_287_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_val_296_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
return v___x_298_;
}
}
else
{
lean_object* v___x_301_; 
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 1, v_buckets_x27_289_);
lean_ctor_set(v___x_269_, 0, v_size_x27_287_);
v___x_301_ = v___x_269_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_size_x27_287_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_buckets_x27_289_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
return v___x_301_;
}
}
}
else
{
lean_object* v___x_303_; lean_object* v_buckets_x27_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_308_; 
lean_inc(v_bkt_284_);
v___x_303_ = lean_box(0);
v_buckets_x27_304_ = lean_array_uset(v_buckets_267_, v___x_283_, v___x_303_);
v___x_305_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__11___redArg(v_a_264_, v_b_265_, v_bkt_284_);
v___x_306_ = lean_array_uset(v_buckets_x27_304_, v___x_283_, v___x_305_);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 1, v___x_306_);
v___x_308_ = v___x_269_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_size_266_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v___x_306_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__2(lean_object* v_a_311_, lean_object* v_e_312_, lean_object* v_a_313_){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_315_ = lean_st_ref_take(v_a_311_);
v___x_316_ = lean_box(0);
v___x_317_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5___redArg(v___x_315_, v_e_312_, v_a_313_);
v___x_318_ = lean_st_ref_put(v_a_311_, v___x_317_);
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__2___boxed(lean_object* v_a_319_, lean_object* v_e_320_, lean_object* v_a_321_, lean_object* v___y_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__2(v_a_319_, v_e_320_, v_a_321_);
lean_dec(v_a_319_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_324_, lean_object* v_x_325_){
_start:
{
if (!lean_is_scalar(v_x_325_))
{
lean_object* v_key_327_; lean_object* v_value_328_; lean_object* v_tail_329_; uint8_t v___x_330_; 
v_key_327_ = lean_ctor_get(v_x_325_, 0);
v_value_328_ = lean_ctor_get(v_x_325_, 1);
v_tail_329_ = lean_ctor_get(v_x_325_, 2);
v___x_330_ = l_Lean_ExprStructEq_beq(v_key_327_, v_a_324_);
if (v___x_330_ == 0)
{
v_x_325_ = v_tail_329_;
goto _start;
}
else
{
lean_object* v___x_332_; 
lean_inc(v_value_328_);
v___x_332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_332_, 0, v_value_328_);
return v___x_332_;
}
}
else
{
lean_object* v___x_326_; 
v___x_326_ = lean_box(0);
return v___x_326_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_333_, lean_object* v_x_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2___redArg(v_a_333_, v_x_334_);
lean_dec(v_x_334_);
lean_dec_ref(v_a_333_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1___redArg(lean_object* v_m_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_buckets_338_; lean_object* v___x_339_; uint64_t v___x_340_; uint64_t v___x_341_; uint64_t v___x_342_; uint64_t v_fold_343_; uint64_t v___x_344_; uint64_t v___x_345_; uint64_t v___x_346_; size_t v___x_347_; size_t v___x_348_; size_t v___x_349_; size_t v___x_350_; size_t v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v_buckets_338_ = lean_ctor_get(v_m_336_, 1);
v___x_339_ = lean_array_get_size(v_buckets_338_);
v___x_340_ = l_Lean_ExprStructEq_hash(v_a_337_);
v___x_341_ = 32ULL;
v___x_342_ = lean_uint64_shift_right(v___x_340_, v___x_341_);
v_fold_343_ = lean_uint64_xor(v___x_340_, v___x_342_);
v___x_344_ = 16ULL;
v___x_345_ = lean_uint64_shift_right(v_fold_343_, v___x_344_);
v___x_346_ = lean_uint64_xor(v_fold_343_, v___x_345_);
v___x_347_ = lean_uint64_to_usize(v___x_346_);
v___x_348_ = lean_usize_of_nat(v___x_339_);
v___x_349_ = ((size_t)1ULL);
v___x_350_ = lean_usize_sub(v___x_348_, v___x_349_);
v___x_351_ = lean_usize_land(v___x_347_, v___x_350_);
v___x_352_ = lean_array_uget_borrowed(v_buckets_338_, v___x_351_);
v___x_353_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2___redArg(v_a_337_, v___x_352_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_354_, lean_object* v_a_355_){
_start:
{
lean_object* v_res_356_; 
v_res_356_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1___redArg(v_m_354_, v_a_355_);
lean_dec_ref(v_a_355_);
lean_dec_ref(v_m_354_);
return v_res_356_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__3(lean_object* v_pre_358_, lean_object* v_post_359_, size_t v_sz_360_, size_t v_i_361_, lean_object* v_bs_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
uint8_t v___x_367_; 
v___x_367_ = lean_usize_dec_lt(v_i_361_, v_sz_360_);
if (v___x_367_ == 0)
{
uint8_t v_tag_368_; 
lean_dec_ref(v_post_359_);
lean_dec_ref(v_pre_358_);
v_tag_368_ = 0;
struct lean_results_1 _res = {v_bs_362_, v_tag_368_};
return _res;
}
else
{
lean_object* v_v_369_; lean_object* v___x_370_; lean_object* v_bs_x27_371_; lean_object* v___y_372_; uint8_t v___y_373_; 
v_v_369_ = lean_array_uget(v_bs_362_, v_i_361_);
v___x_370_ = lean_unsigned_to_nat(0u);
v_bs_x27_371_ = lean_array_uset(v_bs_362_, v_i_361_, v___x_370_);
lean_inc_ref(v_post_359_);
lean_inc_ref(v_pre_358_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_358_, v_post_359_, v_v_369_, v___y_363_, v___y_364_, v___y_365_);
v___y_372_ = _res.v0;
v___y_373_ = _res.v1;
}
if (v___y_373_ == 0)
{
size_t v___x_374_; size_t v___x_375_; lean_object* v___x_376_; 
v___x_374_ = ((size_t)1ULL);
v___x_375_ = lean_usize_add(v_i_361_, v___x_374_);
v___x_376_ = lean_array_uset(v_bs_x27_371_, v_i_361_, v___y_372_);
v_i_361_ = v___x_375_;
v_bs_362_ = v___x_376_;
goto _start;
}
else
{
uint8_t v_tag_379_; 
lean_dec_ref(v_bs_x27_371_);
lean_dec_ref(v_post_359_);
lean_dec_ref(v_pre_358_);
v_tag_379_ = 1;
struct lean_results_1 _res = {v___y_372_, v_tag_379_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__1(lean_object* v___x_380_, lean_object* v_pre_381_, lean_object* v_e_382_, lean_object* v_post_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_){
_start:
{
lean_object* v___y_388_; uint8_t v___y_389_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_380_, v___y_385_, v___y_386_);
v___y_388_ = _res.v0;
v___y_389_ = _res.v1;
}
if (v___y_389_ == 0)
{
lean_object* v___x_390_; 
lean_dec(v___y_388_);
lean_inc_ref(v_pre_381_);
lean_inc(v___y_386_);
lean_inc_ref(v___y_385_);
lean_inc_ref(v_e_382_);
v___x_390_ = lean_apply_4(v_pre_381_, v_e_382_, v___y_385_, v___y_386_, lean_box(0));
if (lean_ptr_tag(v___x_390_) == 0)
{
lean_object* v_a_391_; lean_object* v___y_393_; lean_object* v_f_394_; lean_object* v_args_395_; lean_object* v___y_407_; 
v_a_391_ = lean_ctor_get(v___x_390_, 0);
lean_inc(v_a_391_);
lean_dec_ref_known(v___x_390_, 1);
switch(lean_obj_tag(v_a_391_))
{
case 0:
{
lean_object* v_e_523_; uint8_t v_tag_524_; 
lean_dec_ref(v_post_383_);
lean_dec_ref(v_e_382_);
lean_dec_ref(v_pre_381_);
v_e_523_ = lean_ctor_get(v_a_391_, 0);
lean_inc_ref(v_e_523_);
lean_dec_ref_known(v_a_391_, 1);
v_tag_524_ = 0;
struct lean_results_1 _res = {v_e_523_, v_tag_524_};
return _res;
}
case 1:
{
lean_object* v_e_525_; lean_object* v___y_526_; uint8_t v___y_527_; 
lean_dec_ref(v_e_382_);
v_e_525_ = lean_ctor_get(v_a_391_, 0);
lean_inc_ref(v_e_525_);
lean_dec_ref_known(v_a_391_, 1);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_e_525_, v___y_384_, v___y_385_, v___y_386_);
v___y_526_ = _res.v0;
v___y_527_ = _res.v1;
}
if (v___y_527_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___y_526_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_526_, v___y_527_};
return _res;
}
}
case 2:
{
lean_object* v_e_x3f_530_; 
v_e_x3f_530_ = lean_ctor_get(v_a_391_, 0);
lean_inc(v_e_x3f_530_);
lean_dec_ref_known(v_a_391_, 1);
if (!lean_is_scalar(v_e_x3f_530_))
{
lean_object* v_val_531_; 
lean_dec_ref(v_e_382_);
v_val_531_ = lean_ctor_get(v_e_x3f_530_, 0);
lean_inc(v_val_531_);
lean_dec_ref_known(v_e_x3f_530_, 1);
v___y_407_ = v_val_531_;
goto v___jp_406_;
}
else
{
v___y_407_ = v_e_382_;
goto v___jp_406_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_392_:
{
lean_object* v___y_396_; uint8_t v___y_397_; 
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_f_394_, v___y_384_, v___y_385_, v___y_386_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
if (v___y_397_ == 0)
{
size_t v_sz_398_; size_t v___x_399_; lean_object* v___y_400_; uint8_t v___y_401_; 
v_sz_398_ = lean_array_size(v_args_395_);
v___x_399_ = ((size_t)0ULL);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__3(v_pre_381_, v_post_383_, v_sz_398_, v___x_399_, v_args_395_, v___y_384_, v___y_385_, v___y_386_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
if (v___y_401_ == 0)
{
lean_object* v___x_402_; 
v___x_402_ = l_Lean_Expr_updateAppN(v___y_393_, v___y_396_, v___y_400_);
lean_dec(v___y_400_);
lean_dec_ref(v___y_393_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_402_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
uint8_t v_tag_405_; 
lean_dec(v___y_396_);
lean_dec_ref(v___y_393_);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
v_tag_405_ = 1;
struct lean_results_1 _res = {v___y_400_, v_tag_405_};
return _res;
}
}
else
{
lean_dec_ref(v_args_395_);
lean_dec_ref(v___y_393_);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_396_, v___y_397_};
return _res;
}
}
v___jp_406_:
{
switch(lean_ptr_tag(v___y_407_))
{
case 7:
{
lean_object* v_binderName_408_; lean_object* v_binderType_409_; lean_object* v_body_410_; uint8_t v_binderInfo_411_; lean_object* v___y_412_; uint8_t v___y_413_; 
v_binderName_408_ = lean_ctor_get(v___y_407_, 0);
v_binderType_409_ = lean_ctor_get(v___y_407_, 1);
v_body_410_ = lean_ctor_get(v___y_407_, 2);
v_binderInfo_411_ = lean_ctor_get_uint8(v___y_407_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_409_);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_binderType_409_, v___y_384_, v___y_385_, v___y_386_);
v___y_412_ = _res.v0;
v___y_413_ = _res.v1;
}
if (v___y_413_ == 0)
{
lean_object* v___y_414_; uint8_t v___y_415_; 
lean_inc_ref(v_body_410_);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_body_410_, v___y_384_, v___y_385_, v___y_386_);
v___y_414_ = _res.v0;
v___y_415_ = _res.v1;
}
if (v___y_415_ == 0)
{
size_t v___x_416_; size_t v___x_417_; uint8_t v___x_418_; 
v___x_416_ = lean_ptr_addr(v_binderType_409_);
v___x_417_ = lean_ptr_addr(v___y_412_);
v___x_418_ = lean_usize_dec_eq(v___x_416_, v___x_417_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; 
lean_inc(v_binderName_408_);
lean_dec_ref_known(v___y_407_, 3);
v___x_419_ = l_Lean_Expr_forallE___override(v_binderName_408_, v___y_412_, v___y_414_, v_binderInfo_411_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_419_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
size_t v___x_422_; size_t v___x_423_; uint8_t v___x_424_; 
v___x_422_ = lean_ptr_addr(v_body_410_);
v___x_423_ = lean_ptr_addr(v___y_414_);
v___x_424_ = lean_usize_dec_eq(v___x_422_, v___x_423_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; 
lean_inc(v_binderName_408_);
lean_dec_ref_known(v___y_407_, 3);
v___x_425_ = l_Lean_Expr_forallE___override(v_binderName_408_, v___y_412_, v___y_414_, v_binderInfo_411_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_425_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
uint8_t v___x_428_; 
v___x_428_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_411_, v_binderInfo_411_);
if (v___x_428_ == 0)
{
lean_object* v___x_429_; 
lean_inc(v_binderName_408_);
lean_dec_ref_known(v___y_407_, 3);
v___x_429_ = l_Lean_Expr_forallE___override(v_binderName_408_, v___y_412_, v___y_414_, v_binderInfo_411_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_429_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
lean_dec(v___y_414_);
lean_dec(v___y_412_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___y_407_, v___y_384_, v___y_385_, v___y_386_);
}
}
}
}
else
{
lean_dec(v___y_412_);
lean_dec_ref_known(v___y_407_, 3);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_414_, v___y_415_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_407_, 3);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_412_, v___y_413_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_434_; lean_object* v_binderType_435_; lean_object* v_body_436_; uint8_t v_binderInfo_437_; lean_object* v___y_438_; uint8_t v___y_439_; 
v_binderName_434_ = lean_ctor_get(v___y_407_, 0);
v_binderType_435_ = lean_ctor_get(v___y_407_, 1);
v_body_436_ = lean_ctor_get(v___y_407_, 2);
v_binderInfo_437_ = lean_ctor_get_uint8(v___y_407_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_435_);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_binderType_435_, v___y_384_, v___y_385_, v___y_386_);
v___y_438_ = _res.v0;
v___y_439_ = _res.v1;
}
if (v___y_439_ == 0)
{
lean_object* v___y_440_; uint8_t v___y_441_; 
lean_inc_ref(v_body_436_);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_body_436_, v___y_384_, v___y_385_, v___y_386_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
size_t v___x_442_; size_t v___x_443_; uint8_t v___x_444_; 
v___x_442_ = lean_ptr_addr(v_binderType_435_);
v___x_443_ = lean_ptr_addr(v___y_438_);
v___x_444_ = lean_usize_dec_eq(v___x_442_, v___x_443_);
if (v___x_444_ == 0)
{
lean_object* v___x_445_; 
lean_inc(v_binderName_434_);
lean_dec_ref_known(v___y_407_, 3);
v___x_445_ = l_Lean_Expr_lam___override(v_binderName_434_, v___y_438_, v___y_440_, v_binderInfo_437_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_445_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
size_t v___x_448_; size_t v___x_449_; uint8_t v___x_450_; 
v___x_448_ = lean_ptr_addr(v_body_436_);
v___x_449_ = lean_ptr_addr(v___y_440_);
v___x_450_ = lean_usize_dec_eq(v___x_448_, v___x_449_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; 
lean_inc(v_binderName_434_);
lean_dec_ref_known(v___y_407_, 3);
v___x_451_ = l_Lean_Expr_lam___override(v_binderName_434_, v___y_438_, v___y_440_, v_binderInfo_437_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_451_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
uint8_t v___x_454_; 
v___x_454_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_437_, v_binderInfo_437_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; 
lean_inc(v_binderName_434_);
lean_dec_ref_known(v___y_407_, 3);
v___x_455_ = l_Lean_Expr_lam___override(v_binderName_434_, v___y_438_, v___y_440_, v_binderInfo_437_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_455_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
lean_dec(v___y_440_);
lean_dec(v___y_438_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___y_407_, v___y_384_, v___y_385_, v___y_386_);
}
}
}
}
else
{
lean_dec(v___y_438_);
lean_dec_ref_known(v___y_407_, 3);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_440_, v___y_441_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_407_, 3);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_438_, v___y_439_};
return _res;
}
}
case 8:
{
lean_object* v_declName_460_; lean_object* v_type_461_; lean_object* v_value_462_; lean_object* v_body_463_; uint8_t v_nondep_464_; lean_object* v___y_465_; uint8_t v___y_466_; 
v_declName_460_ = lean_ctor_get(v___y_407_, 0);
v_type_461_ = lean_ctor_get(v___y_407_, 1);
v_value_462_ = lean_ctor_get(v___y_407_, 2);
v_body_463_ = lean_ctor_get(v___y_407_, 3);
v_nondep_464_ = lean_ctor_get_uint8(v___y_407_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_461_);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_type_461_, v___y_384_, v___y_385_, v___y_386_);
v___y_465_ = _res.v0;
v___y_466_ = _res.v1;
}
if (v___y_466_ == 0)
{
lean_object* v___y_467_; uint8_t v___y_468_; 
lean_inc_ref(v_value_462_);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_value_462_, v___y_384_, v___y_385_, v___y_386_);
v___y_467_ = _res.v0;
v___y_468_ = _res.v1;
}
if (v___y_468_ == 0)
{
lean_object* v___y_469_; uint8_t v___y_470_; 
lean_inc_ref(v_body_463_);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_body_463_, v___y_384_, v___y_385_, v___y_386_);
v___y_469_ = _res.v0;
v___y_470_ = _res.v1;
}
if (v___y_470_ == 0)
{
size_t v___x_471_; size_t v___x_472_; uint8_t v___x_473_; 
v___x_471_ = lean_ptr_addr(v_type_461_);
v___x_472_ = lean_ptr_addr(v___y_465_);
v___x_473_ = lean_usize_dec_eq(v___x_471_, v___x_472_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; 
lean_inc(v_declName_460_);
lean_dec_ref_known(v___y_407_, 4);
v___x_474_ = l_Lean_Expr_letE___override(v_declName_460_, v___y_465_, v___y_467_, v___y_469_, v_nondep_464_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_474_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
size_t v___x_477_; size_t v___x_478_; uint8_t v___x_479_; 
v___x_477_ = lean_ptr_addr(v_value_462_);
v___x_478_ = lean_ptr_addr(v___y_467_);
v___x_479_ = lean_usize_dec_eq(v___x_477_, v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
lean_inc(v_declName_460_);
lean_dec_ref_known(v___y_407_, 4);
v___x_480_ = l_Lean_Expr_letE___override(v_declName_460_, v___y_465_, v___y_467_, v___y_469_, v_nondep_464_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_480_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
size_t v___x_483_; size_t v___x_484_; uint8_t v___x_485_; 
v___x_483_ = lean_ptr_addr(v_body_463_);
v___x_484_ = lean_ptr_addr(v___y_469_);
v___x_485_ = lean_usize_dec_eq(v___x_483_, v___x_484_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; 
lean_inc(v_declName_460_);
lean_dec_ref_known(v___y_407_, 4);
v___x_486_ = l_Lean_Expr_letE___override(v_declName_460_, v___y_465_, v___y_467_, v___y_469_, v_nondep_464_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_486_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
lean_dec(v___y_469_);
lean_dec(v___y_467_);
lean_dec(v___y_465_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___y_407_, v___y_384_, v___y_385_, v___y_386_);
}
}
}
}
else
{
lean_dec(v___y_467_);
lean_dec(v___y_465_);
lean_dec_ref_known(v___y_407_, 4);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_469_, v___y_470_};
return _res;
}
}
else
{
lean_dec(v___y_465_);
lean_dec_ref_known(v___y_407_, 4);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_467_, v___y_468_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_407_, 4);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_465_, v___y_466_};
return _res;
}
}
case 5:
{
lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_491_ = l_Lean_Expr_getAppFn(v___y_407_);
v___x_492_ = l_Lean_Expr_isApp(v___y_407_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; 
v___x_493_ = ((lean_object*)(l_Lean_Meta_delta_x3f___closed__0));
v___y_393_ = v___y_407_;
v_f_394_ = v___x_491_;
v_args_395_ = v___x_493_;
goto v___jp_392_;
}
else
{
lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_494_ = l_Lean_Expr_getAppNumArgs(v___y_407_);
v___x_495_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_494_, v___y_407_);
lean_dec(v___x_494_);
v___y_393_ = v___y_407_;
v_f_394_ = v___x_491_;
v_args_395_ = v___x_495_;
goto v___jp_392_;
}
}
case 10:
{
lean_object* v_data_496_; lean_object* v_expr_497_; lean_object* v___y_498_; uint8_t v___y_499_; 
v_data_496_ = lean_ctor_get(v___y_407_, 0);
v_expr_497_ = lean_ctor_get(v___y_407_, 1);
lean_inc_ref(v_expr_497_);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_expr_497_, v___y_384_, v___y_385_, v___y_386_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
size_t v___x_500_; size_t v___x_501_; uint8_t v___x_502_; 
v___x_500_ = lean_ptr_addr(v_expr_497_);
v___x_501_ = lean_ptr_addr(v___y_498_);
v___x_502_ = lean_usize_dec_eq(v___x_500_, v___x_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; 
lean_inc(v_data_496_);
lean_dec_ref_known(v___y_407_, 2);
v___x_503_ = l_Lean_Expr_mdata___override(v_data_496_, v___y_498_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_503_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
lean_dec(v___y_498_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___y_407_, v___y_384_, v___y_385_, v___y_386_);
}
}
else
{
lean_dec_ref_known(v___y_407_, 2);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_498_, v___y_499_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_508_; lean_object* v_idx_509_; lean_object* v_struct_510_; lean_object* v___y_511_; uint8_t v___y_512_; 
v_typeName_508_ = lean_ctor_get(v___y_407_, 0);
v_idx_509_ = lean_ctor_get(v___y_407_, 1);
v_struct_510_ = lean_ctor_get(v___y_407_, 2);
lean_inc_ref(v_struct_510_);
lean_inc_ref(v_post_383_);
lean_inc_ref(v_pre_381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_381_, v_post_383_, v_struct_510_, v___y_384_, v___y_385_, v___y_386_);
v___y_511_ = _res.v0;
v___y_512_ = _res.v1;
}
if (v___y_512_ == 0)
{
size_t v___x_513_; size_t v___x_514_; uint8_t v___x_515_; 
v___x_513_ = lean_ptr_addr(v_struct_510_);
v___x_514_ = lean_ptr_addr(v___y_511_);
v___x_515_ = lean_usize_dec_eq(v___x_513_, v___x_514_);
if (v___x_515_ == 0)
{
lean_object* v___x_516_; 
lean_inc(v_idx_509_);
lean_inc(v_typeName_508_);
lean_dec_ref_known(v___y_407_, 3);
v___x_516_ = l_Lean_Expr_proj___override(v_typeName_508_, v_idx_509_, v___y_511_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___x_516_, v___y_384_, v___y_385_, v___y_386_);
}
else
{
lean_dec(v___y_511_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___y_407_, v___y_384_, v___y_385_, v___y_386_);
}
}
else
{
lean_dec_ref_known(v___y_407_, 3);
lean_dec_ref(v_post_383_);
lean_dec_ref(v_pre_381_);
struct lean_results_1 _res = {v___y_511_, v___y_512_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_381_, v_post_383_, v___y_407_, v___y_384_, v___y_385_, v___y_386_);
}
}
}
}
else
{
lean_object* v_a_532_; uint8_t v_tag_533_; 
lean_dec_ref(v_post_383_);
lean_dec_ref(v_e_382_);
lean_dec_ref(v_pre_381_);
v_a_532_ = lean_ctor_get(v___x_390_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v___x_390_, 1);
v_tag_533_ = 1;
struct lean_results_1 _res = {v_a_532_, v_tag_533_};
return _res;
}
}
else
{
uint8_t v_tag_534_; 
lean_dec_ref(v_post_383_);
lean_dec_ref(v_e_382_);
lean_dec_ref(v_pre_381_);
v_tag_534_ = 1;
struct lean_results_1 _res = {v___y_388_, v_tag_534_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__1___boxed(lean_object* v___x_535_, lean_object* v_pre_536_, lean_object* v_e_537_, lean_object* v_post_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__1(v___x_535_, v_pre_536_, v_e_537_, v_post_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
return v_res_543_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(lean_object* v_pre_544_, lean_object* v_post_545_, lean_object* v_e_546_, lean_object* v_a_547_, lean_object* v___y_548_, lean_object* v___y_549_){
_start:
{
lean_object* v___x_551_; lean_object* v___y_552_; uint8_t v___y_553_; 
lean_inc(v_a_547_);
v___x_551_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_551_, 0, lean_box(0));
lean_closure_set(v___x_551_, 1, lean_box(0));
lean_closure_set(v___x_551_, 2, v_a_547_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__0(lean_box(0), v___x_551_, v___y_548_, v___y_549_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
lean_object* v___x_554_; 
v___x_554_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1___redArg(v___y_552_, v_e_546_);
lean_dec(v___y_552_);
if (!lean_is_scalar(v___x_554_))
{
lean_object* v_val_564_; uint8_t v_tag_565_; 
lean_dec_ref(v_e_546_);
lean_dec_ref(v_post_545_);
lean_dec_ref(v_pre_544_);
v_val_564_ = lean_ctor_get(v___x_554_, 0);
lean_inc(v_val_564_);
lean_dec_ref_known(v___x_554_, 1);
v_tag_565_ = 0;
struct lean_results_1 _res = {v_val_564_, v_tag_565_};
return _res;
}
else
{
lean_object* v___x_555_; lean_object* v___f_556_; lean_object* v___y_557_; uint8_t v___y_558_; 
v___x_555_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_546_);
v___f_556_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_556_, 0, v___x_555_);
lean_closure_set(v___f_556_, 1, v_pre_544_);
lean_closure_set(v___f_556_, 2, v_e_546_);
lean_closure_set(v___f_556_, 3, v_post_545_);
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4___redArg(v___f_556_, v_a_547_, v___y_548_, v___y_549_);
v___y_557_ = _res.v0;
v___y_558_ = _res.v1;
}
if (v___y_558_ == 0)
{
lean_object* v___f_559_; lean_object* v___y_560_; uint8_t v___y_561_; 
lean_inc(v___y_557_);
lean_inc(v_a_547_);
v___f_559_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_559_, 0, v_a_547_);
lean_closure_set(v___f_559_, 1, v_e_546_);
lean_closure_set(v___f_559_, 2, v___y_557_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___lam__0(lean_box(0), v___f_559_, v___y_548_, v___y_549_);
v___y_560_ = _res.v0;
v___y_561_ = _res.v1;
}
if (v___y_561_ == 0)
{
uint8_t v_tag_562_; 
lean_dec(v___y_560_);
v_tag_562_ = 0;
struct lean_results_1 _res = {v___y_557_, v_tag_562_};
return _res;
}
else
{
uint8_t v_tag_563_; 
lean_dec(v___y_557_);
v_tag_563_ = 1;
struct lean_results_1 _res = {v___y_560_, v_tag_563_};
return _res;
}
}
else
{
lean_dec_ref(v_e_546_);
struct lean_results_1 _res = {v___y_557_, v___y_558_};
return _res;
}
}
}
else
{
uint8_t v_tag_566_; 
lean_dec_ref(v_e_546_);
lean_dec_ref(v_post_545_);
lean_dec_ref(v_pre_544_);
v_tag_566_ = 1;
struct lean_results_1 _res = {v___y_552_, v_tag_566_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(lean_object* v_pre_567_, lean_object* v_post_568_, lean_object* v_e_569_, lean_object* v_a_570_, lean_object* v___y_571_, lean_object* v___y_572_){
_start:
{
lean_object* v___x_574_; 
lean_inc_ref(v_post_568_);
lean_inc(v___y_572_);
lean_inc_ref(v___y_571_);
lean_inc_ref(v_e_569_);
v___x_574_ = lean_apply_4(v_post_568_, v_e_569_, v___y_571_, v___y_572_, lean_box(0));
if (lean_ptr_tag(v___x_574_) == 0)
{
lean_object* v_a_575_; 
v_a_575_ = lean_ctor_get(v___x_574_, 0);
lean_inc(v_a_575_);
lean_dec_ref_known(v___x_574_, 1);
switch(lean_obj_tag(v_a_575_))
{
case 0:
{
lean_object* v_e_576_; uint8_t v_tag_577_; 
lean_dec_ref(v_e_569_);
lean_dec_ref(v_post_568_);
lean_dec_ref(v_pre_567_);
v_e_576_ = lean_ctor_get(v_a_575_, 0);
lean_inc_ref(v_e_576_);
lean_dec_ref_known(v_a_575_, 1);
v_tag_577_ = 0;
struct lean_results_1 _res = {v_e_576_, v_tag_577_};
return _res;
}
case 1:
{
lean_object* v_e_578_; 
lean_dec_ref(v_e_569_);
v_e_578_ = lean_ctor_get(v_a_575_, 0);
lean_inc_ref(v_e_578_);
lean_dec_ref_known(v_a_575_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_567_, v_post_568_, v_e_578_, v_a_570_, v___y_571_, v___y_572_);
}
case 2:
{
lean_object* v_e_x3f_581_; 
lean_dec_ref(v_post_568_);
lean_dec_ref(v_pre_567_);
v_e_x3f_581_ = lean_ctor_get(v_a_575_, 0);
lean_inc(v_e_x3f_581_);
lean_dec_ref_known(v_a_575_, 1);
if (!lean_is_scalar(v_e_x3f_581_))
{
lean_object* v_val_583_; uint8_t v_tag_584_; 
lean_dec_ref(v_e_569_);
v_val_583_ = lean_ctor_get(v_e_x3f_581_, 0);
lean_inc(v_val_583_);
lean_dec_ref_known(v_e_x3f_581_, 1);
v_tag_584_ = 0;
struct lean_results_1 _res = {v_val_583_, v_tag_584_};
return _res;
}
else
{
uint8_t v_tag_582_; 
v_tag_582_ = 0;
struct lean_results_1 _res = {v_e_569_, v_tag_582_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_585_; uint8_t v_tag_586_; 
lean_dec_ref(v_e_569_);
lean_dec_ref(v_post_568_);
lean_dec_ref(v_pre_567_);
v_a_585_ = lean_ctor_get(v___x_574_, 0);
lean_inc(v_a_585_);
lean_dec_ref_known(v___x_574_, 1);
v_tag_586_ = 1;
struct lean_results_1 _res = {v_a_585_, v_tag_586_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_587_, lean_object* v_post_588_, lean_object* v_e_589_, lean_object* v_a_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
lean_object* v_res_594_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__2(v_pre_587_, v_post_588_, v_e_589_, v_a_590_, v___y_591_, v___y_592_);
v_res_594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_594_, 0, _res.v0);
}
lean_dec(v___y_592_);
lean_dec_ref(v___y_591_);
lean_dec(v_a_590_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_595_, lean_object* v_post_596_, lean_object* v_sz_597_, lean_object* v_i_598_, lean_object* v_bs_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
size_t v_sz_boxed_604_; size_t v_i_boxed_605_; lean_object* v_res_606_; 
v_sz_boxed_604_ = lean_unbox_usize(v_sz_597_);
lean_dec(v_sz_597_);
v_i_boxed_605_ = lean_unbox_usize(v_i_598_);
lean_dec(v_i_598_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__3(v_pre_595_, v_post_596_, v_sz_boxed_604_, v_i_boxed_605_, v_bs_599_, v___y_600_, v___y_601_, v___y_602_);
v_res_606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_606_, 0, _res.v0);
}
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
lean_dec(v___y_600_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0___boxed(lean_object* v_pre_607_, lean_object* v_post_608_, lean_object* v_e_609_, lean_object* v_a_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_res_614_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_607_, v_post_608_, v_e_609_, v_a_610_, v___y_611_, v___y_612_);
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
lean_dec(v_a_610_);
return v_res_614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___lam__0(lean_object* v_00_u03b1_615_, lean_object* v_x_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v___x_620_; uint8_t v_tag_621_; 
v___x_620_ = lean_apply_1(v_x_616_, lean_box(0));
v_tag_621_ = 0;
struct lean_results_1 _res = {v___x_620_, v_tag_621_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___lam__0___boxed(lean_object* v_00_u03b1_622_, lean_object* v_x_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_){
_start:
{
lean_object* v_res_627_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___lam__0(v_00_u03b1_622_, v_x_623_, v___y_624_, v___y_625_);
v_res_627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_627_, 0, _res.v0);
}
lean_dec(v___y_625_);
lean_dec_ref(v___y_624_);
return v_res_627_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__0(void){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_628_ = lean_box(0);
v___x_629_ = lean_unsigned_to_nat(16u);
v___x_630_ = lean_mk_array(v___x_629_, v___x_628_);
return v___x_630_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__1(void){
_start:
{
lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_631_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__0);
v___x_632_ = lean_unsigned_to_nat(0u);
v___x_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_633_, 0, v___x_632_);
lean_ctor_set(v___x_633_, 1, v___x_631_);
return v___x_633_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__2(void){
_start:
{
lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_634_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__1, &l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__1_once, _init_l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__1);
v___x_635_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_635_, 0, lean_box(0));
lean_closure_set(v___x_635_, 1, lean_box(0));
lean_closure_set(v___x_635_, 2, v___x_634_);
return v___x_635_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0(lean_object* v_input_636_, lean_object* v_pre_637_, lean_object* v_post_638_, lean_object* v___y_639_, lean_object* v___y_640_){
_start:
{
lean_object* v___x_642_; lean_object* v___y_643_; uint8_t v___y_644_; lean_object* v___y_645_; uint8_t v___y_646_; 
v___x_642_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___closed__2);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___lam__0(lean_box(0), v___x_642_, v___y_639_, v___y_640_);
v___y_643_ = _res.v0;
v___y_644_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0(v_pre_637_, v_post_638_, v_input_636_, v___y_643_, v___y_639_, v___y_640_);
v___y_645_ = _res.v0;
v___y_646_ = _res.v1;
}
if (v___y_646_ == 0)
{
lean_object* v___x_647_; lean_object* v___y_648_; uint8_t v___y_649_; uint8_t v_tag_650_; 
v___x_647_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_647_, 0, lean_box(0));
lean_closure_set(v___x_647_, 1, lean_box(0));
lean_closure_set(v___x_647_, 2, v___y_643_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___lam__0(lean_box(0), v___x_647_, v___y_639_, v___y_640_);
v___y_648_ = _res.v0;
v___y_649_ = _res.v1;
}
lean_dec(v___y_648_);
v_tag_650_ = 0;
struct lean_results_1 _res = {v___y_645_, v_tag_650_};
return _res;
}
else
{
lean_dec(v___y_643_);
struct lean_results_1 _res = {v___y_645_, v___y_646_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0___boxed(lean_object* v_input_651_, lean_object* v_pre_652_, lean_object* v_post_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0(v_input_651_, v_pre_652_, v_post_653_, v___y_654_, v___y_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
return v_res_657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_deltaExpand(lean_object* v_e_659_, lean_object* v_p_660_, uint8_t v_allowOpaque_661_, lean_object* v_a_662_, lean_object* v_a_663_){
_start:
{
lean_object* v___x_665_; lean_object* v___f_666_; lean_object* v___f_667_; 
v___x_665_ = lean_box(v_allowOpaque_661_);
v___f_666_ = lean_alloc_closure((void*)(l_Lean_Meta_deltaExpand___lam__0___boxed), 6, 2);
lean_closure_set(v___f_666_, 0, v_p_660_);
lean_closure_set(v___f_666_, 1, v___x_665_);
v___f_667_ = ((lean_object*)(l_Lean_Meta_deltaExpand___closed__0));
return l_Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0(v_e_659_, v___f_666_, v___f_667_, v_a_662_, v_a_663_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_deltaExpand___boxed(lean_object* v_e_670_, lean_object* v_p_671_, lean_object* v_allowOpaque_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_){
_start:
{
uint8_t v_allowOpaque_boxed_676_; lean_object* v_res_677_; 
v_allowOpaque_boxed_676_ = lean_unbox(v_allowOpaque_672_);
{
struct lean_results_1 _res = l_Lean_Meta_deltaExpand(v_e_670_, v_p_671_, v_allowOpaque_boxed_676_, v_a_673_, v_a_674_);
v_res_677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_677_, 0, _res.v0);
}
lean_dec(v_a_674_);
lean_dec_ref(v_a_673_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_678_, lean_object* v_m_679_, lean_object* v_a_680_){
_start:
{
lean_object* v___x_681_; 
v___x_681_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1___redArg(v_m_679_, v_a_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_682_, lean_object* v_m_683_, lean_object* v_a_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1(v_00_u03b2_682_, v_m_683_, v_a_684_);
lean_dec_ref(v_a_684_);
lean_dec_ref(v_m_683_);
return v_res_685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_686_, lean_object* v_ref_687_, lean_object* v___y_688_, lean_object* v___y_689_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_687_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_693_, lean_object* v_ref_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
lean_object* v_res_698_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_693_, v_ref_694_, v___y_695_, v___y_696_);
v_res_698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_698_, 0, _res.v0);
}
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
return v_res_698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_699_, lean_object* v___y_700_, lean_object* v___y_701_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
lean_object* v_res_709_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_705_, v___y_706_, v___y_707_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
return v_res_709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_710_, lean_object* v_x_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4___redArg(v_x_711_, v___y_712_, v___y_713_, v___y_714_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_718_, lean_object* v_x_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v_res_724_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__4(v_00_u03b1_718_, v_x_719_, v___y_720_, v___y_721_, v___y_722_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_725_, lean_object* v_m_726_, lean_object* v_a_727_, lean_object* v_b_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5___redArg(v_m_726_, v_a_727_, v_b_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_730_, lean_object* v_a_731_, lean_object* v_x_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2___redArg(v_a_731_, v_x_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_734_, lean_object* v_a_735_, lean_object* v_x_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_734_, v_a_735_, v_x_736_);
lean_dec(v_x_736_);
lean_dec_ref(v_a_735_);
return v_res_737_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_738_, lean_object* v_a_739_, lean_object* v_x_740_){
_start:
{
uint8_t v___x_741_; 
v___x_741_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9___redArg(v_a_739_, v_x_740_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_742_, lean_object* v_a_743_, lean_object* v_x_744_){
_start:
{
uint8_t v_res_745_; lean_object* v_r_746_; 
v_res_745_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_742_, v_a_743_, v_x_744_);
lean_dec(v_x_744_);
lean_dec_ref(v_a_743_);
v_r_746_ = lean_box(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_747_, lean_object* v_data_748_){
_start:
{
lean_object* v___x_749_; 
v___x_749_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10___redArg(v_data_748_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_750_, lean_object* v_a_751_, lean_object* v_b_752_, lean_object* v_x_753_){
_start:
{
lean_object* v___x_754_; 
v___x_754_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__11___redArg(v_a_751_, v_b_752_, v_x_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_755_, lean_object* v_i_756_, lean_object* v_source_757_, lean_object* v_target_758_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_756_, v_source_757_, v_target_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_760_, lean_object* v_x_761_, lean_object* v_x_762_){
_start:
{
lean_object* v___x_763_; 
v___x_763_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_deltaExpand_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_761_, v_x_762_);
return v___x_763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___redArg(lean_object* v_mvarId_764_, lean_object* v_x_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_){
_start:
{
lean_object* v___y_771_; uint8_t v___y_772_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_764_, v_x_765_, v___y_766_, v___y_767_, v___y_768_, v___y_769_);
v___y_771_ = _res.v0;
v___y_772_ = _res.v1;
}
if (v___y_772_ == 0)
{
uint8_t v_tag_773_; 
v_tag_773_ = 0;
struct lean_results_1 _res = {v___y_771_, v_tag_773_};
return _res;
}
else
{
uint8_t v_tag_774_; 
v_tag_774_ = 1;
struct lean_results_1 _res = {v___y_771_, v_tag_774_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___redArg___boxed(lean_object* v_mvarId_775_, lean_object* v_x_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_){
_start:
{
lean_object* v_res_782_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___redArg(v_mvarId_775_, v_x_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
v_res_782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_782_, 0, _res.v0);
}
lean_dec(v___y_780_);
lean_dec_ref(v___y_779_);
lean_dec(v___y_778_);
lean_dec_ref(v___y_777_);
return v_res_782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0(lean_object* v_00_u03b1_783_, lean_object* v_mvarId_784_, lean_object* v_x_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___redArg(v_mvarId_784_, v_x_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___boxed(lean_object* v_00_u03b1_793_, lean_object* v_mvarId_794_, lean_object* v_x_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v_res_801_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0(v_00_u03b1_793_, v_mvarId_794_, v_x_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_deltaTarget___lam__0(lean_object* v_mvarId_802_, lean_object* v___x_803_, lean_object* v_p_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
lean_object* v___y_810_; uint8_t v___y_811_; 
lean_inc(v_mvarId_802_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_802_, v___x_803_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
v___y_810_ = _res.v0;
v___y_811_ = _res.v1;
}
if (v___y_811_ == 0)
{
lean_object* v___y_812_; uint8_t v___y_813_; 
lean_dec(v___y_810_);
lean_inc(v_mvarId_802_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_802_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
v___y_812_ = _res.v0;
v___y_813_ = _res.v1;
}
if (v___y_813_ == 0)
{
uint8_t v___x_814_; lean_object* v___y_815_; uint8_t v___y_816_; 
v___x_814_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_deltaExpand(v___y_812_, v_p_804_, v___x_814_, v___y_807_, v___y_808_);
v___y_815_ = _res.v0;
v___y_816_ = _res.v1;
}
if (v___y_816_ == 0)
{
return l_Lean_MVarId_change(v_mvarId_802_, v___y_815_, v___x_814_, v___y_805_, v___y_806_, v___y_807_, v___y_808_);
}
else
{
uint8_t v_tag_819_; 
lean_dec(v_mvarId_802_);
v_tag_819_ = 1;
struct lean_results_1 _res = {v___y_815_, v_tag_819_};
return _res;
}
}
else
{
uint8_t v_tag_820_; 
lean_dec_ref(v_p_804_);
lean_dec(v_mvarId_802_);
v_tag_820_ = 1;
struct lean_results_1 _res = {v___y_812_, v_tag_820_};
return _res;
}
}
else
{
uint8_t v_tag_821_; 
lean_dec_ref(v_p_804_);
lean_dec(v_mvarId_802_);
v_tag_821_ = 1;
struct lean_results_1 _res = {v___y_810_, v_tag_821_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_deltaTarget___lam__0___boxed(lean_object* v_mvarId_822_, lean_object* v___x_823_, lean_object* v_p_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
lean_object* v_res_830_; 
{
struct lean_results_1 _res = l_Lean_MVarId_deltaTarget___lam__0(v_mvarId_822_, v___x_823_, v_p_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_);
v_res_830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_830_, 0, _res.v0);
}
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
lean_dec(v___y_826_);
lean_dec_ref(v___y_825_);
return v_res_830_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_deltaTarget(lean_object* v_mvarId_834_, lean_object* v_p_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_){
_start:
{
lean_object* v___x_841_; lean_object* v___f_842_; 
v___x_841_ = ((lean_object*)(l_Lean_MVarId_deltaTarget___closed__1));
lean_inc(v_mvarId_834_);
v___f_842_ = lean_alloc_closure((void*)(l_Lean_MVarId_deltaTarget___lam__0___boxed), 8, 3);
lean_closure_set(v___f_842_, 0, v_mvarId_834_);
lean_closure_set(v___f_842_, 1, v___x_841_);
lean_closure_set(v___f_842_, 2, v_p_835_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___redArg(v_mvarId_834_, v___f_842_, v_a_836_, v_a_837_, v_a_838_, v_a_839_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_deltaTarget___boxed(lean_object* v_mvarId_845_, lean_object* v_p_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
lean_object* v_res_852_; 
{
struct lean_results_1 _res = l_Lean_MVarId_deltaTarget(v_mvarId_845_, v_p_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
v_res_852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_852_, 0, _res.v0);
}
lean_dec(v_a_850_);
lean_dec_ref(v_a_849_);
lean_dec(v_a_848_);
lean_dec_ref(v_a_847_);
return v_res_852_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_deltaLocalDecl___lam__0(lean_object* v_mvarId_853_, lean_object* v___x_854_, lean_object* v_fvarId_855_, lean_object* v_p_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
lean_object* v___y_862_; uint8_t v___y_863_; 
lean_inc(v_mvarId_853_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_853_, v___x_854_, v___y_857_, v___y_858_, v___y_859_, v___y_860_);
v___y_862_ = _res.v0;
v___y_863_ = _res.v1;
}
if (v___y_863_ == 0)
{
lean_object* v___y_864_; uint8_t v___y_865_; 
lean_dec(v___y_862_);
lean_inc(v_fvarId_855_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_855_, v___y_857_, v___y_859_, v___y_860_);
v___y_864_ = _res.v0;
v___y_865_ = _res.v1;
}
if (v___y_865_ == 0)
{
uint8_t v___x_866_; lean_object* v___y_867_; uint8_t v___y_868_; 
v___x_866_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_deltaExpand(v___y_864_, v_p_856_, v___x_866_, v___y_859_, v___y_860_);
v___y_867_ = _res.v0;
v___y_868_ = _res.v1;
}
if (v___y_868_ == 0)
{
return l_Lean_MVarId_changeLocalDecl(v_mvarId_853_, v_fvarId_855_, v___y_867_, v___x_866_, v___y_857_, v___y_858_, v___y_859_, v___y_860_);
}
else
{
uint8_t v_tag_871_; 
lean_dec(v_fvarId_855_);
lean_dec(v_mvarId_853_);
v_tag_871_ = 1;
struct lean_results_1 _res = {v___y_867_, v_tag_871_};
return _res;
}
}
else
{
uint8_t v_tag_872_; 
lean_dec_ref(v_p_856_);
lean_dec(v_fvarId_855_);
lean_dec(v_mvarId_853_);
v_tag_872_ = 1;
struct lean_results_1 _res = {v___y_864_, v_tag_872_};
return _res;
}
}
else
{
uint8_t v_tag_873_; 
lean_dec_ref(v_p_856_);
lean_dec(v_fvarId_855_);
lean_dec(v_mvarId_853_);
v_tag_873_ = 1;
struct lean_results_1 _res = {v___y_862_, v_tag_873_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_deltaLocalDecl___lam__0___boxed(lean_object* v_mvarId_874_, lean_object* v___x_875_, lean_object* v_fvarId_876_, lean_object* v_p_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_){
_start:
{
lean_object* v_res_883_; 
{
struct lean_results_1 _res = l_Lean_MVarId_deltaLocalDecl___lam__0(v_mvarId_874_, v___x_875_, v_fvarId_876_, v_p_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_);
v_res_883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_883_, 0, _res.v0);
}
lean_dec(v___y_881_);
lean_dec_ref(v___y_880_);
lean_dec(v___y_879_);
lean_dec_ref(v___y_878_);
return v_res_883_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_deltaLocalDecl(lean_object* v_mvarId_884_, lean_object* v_fvarId_885_, lean_object* v_p_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_){
_start:
{
lean_object* v___x_892_; lean_object* v___f_893_; 
v___x_892_ = ((lean_object*)(l_Lean_MVarId_deltaTarget___closed__1));
lean_inc(v_mvarId_884_);
v___f_893_ = lean_alloc_closure((void*)(l_Lean_MVarId_deltaLocalDecl___lam__0___boxed), 9, 4);
lean_closure_set(v___f_893_, 0, v_mvarId_884_);
lean_closure_set(v___f_893_, 1, v___x_892_);
lean_closure_set(v___f_893_, 2, v_fvarId_885_);
lean_closure_set(v___f_893_, 3, v_p_886_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_deltaTarget_spec__0___redArg(v_mvarId_884_, v___f_893_, v_a_887_, v_a_888_, v_a_889_, v_a_890_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_deltaLocalDecl___boxed(lean_object* v_mvarId_896_, lean_object* v_fvarId_897_, lean_object* v_p_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_){
_start:
{
lean_object* v_res_904_; 
{
struct lean_results_1 _res = l_Lean_MVarId_deltaLocalDecl(v_mvarId_896_, v_fvarId_897_, v_p_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
v_res_904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_904_, 0, _res.v0);
}
lean_dec(v_a_902_);
lean_dec_ref(v_a_901_);
lean_dec(v_a_900_);
lean_dec_ref(v_a_899_);
return v_res_904_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Delta(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Delta(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* initialize_Lean_Meta_Transform(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Delta(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Delta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Delta(builtin);
}
#ifdef __cplusplus
}
#endif
