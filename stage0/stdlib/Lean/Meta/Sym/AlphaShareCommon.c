// Lean compiler output
// Module: Lean.Meta.Sym.AlphaShareCommon
// Imports: public import Lean.Meta.Sym.ExprPtr public import Lean.Environment import Init.Grind.Util import Lean.ReducibilityAttrs import Lean.ProjFns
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_of_nat(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_KVMap_eqv(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Lean_getReducibilityStatusCore(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_isProjectionFn(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_findKeyDAux___redArg(lean_object*, lean_object*, size_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_findEntry_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild___boxed(lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_isGrindGadget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Sym_isGrindGadget___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_isGrindGadget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Sym_isGrindGadget___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_isGrindGadget___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "EqMatch"};
static const lean_object* l_Lean_Meta_Sym_isGrindGadget___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_isGrindGadget___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_isGrindGadget___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_isGrindGadget___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__2_value),LEAN_SCALAR_PTR_LITERAL(128, 191, 100, 49, 216, 68, 143, 22)}};
static const lean_object* l_Lean_Meta_Sym_isGrindGadget___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_isGrindGadget___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "MatchCond"};
static const lean_object* l_Lean_Meta_Sym_isGrindGadget___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_isGrindGadget___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_isGrindGadget___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_isGrindGadget___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__4_value),LEAN_SCALAR_PTR_LITERAL(109, 233, 187, 249, 156, 65, 204, 232)}};
static const lean_object* l_Lean_Meta_Sym_isGrindGadget___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__5_value;
static const lean_string_object l_Lean_Meta_Sym_isGrindGadget___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "nestedDecidable"};
static const lean_object* l_Lean_Meta_Sym_isGrindGadget___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_isGrindGadget___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_isGrindGadget___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_isGrindGadget___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__6_value),LEAN_SCALAR_PTR_LITERAL(65, 76, 105, 85, 179, 183, 200, 153)}};
static const lean_object* l_Lean_Meta_Sym_isGrindGadget___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_isGrindGadget___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_isGrindGadget(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isGrindGadget___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_isUnfoldReducibleCandidate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isUnfoldReducibleCandidate___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Meta_Sym_instHashableAlphaKey___private__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instHashableAlphaKey___private__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_instHashableAlphaKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_instHashableAlphaKey___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_instHashableAlphaKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_instHashableAlphaKey = (const lean_object*)&l_Lean_Meta_Sym_instHashableAlphaKey___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_instBEqAlphaKey___private__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instBEqAlphaKey___private__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_instBEqAlphaKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_instBEqAlphaKey___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_instBEqAlphaKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Sym_instBEqAlphaKey = (const lean_object*)&l_Lean_Meta_Sym_instBEqAlphaKey___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_isReducible(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_isReducible___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "__dummy__"};
static const lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 141, 137, 132, 208, 124, 31, 129)}};
static const lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0(lean_object*, lean_object*, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlpha(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlpha___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visitInc(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visitInc___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlphaInc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlphaInc___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(lean_object* v_e_1_){
_start:
{
switch(lean_ptr_tag(v_e_1_))
{
case 5:
{
size_t v___x_7_; size_t v___x_8_; size_t v___x_9_; uint64_t v___x_10_; 
v___x_7_ = lean_ptr_addr(v_e_1_);
v___x_8_ = ((size_t)3ULL);
v___x_9_ = lean_usize_shift_right(v___x_7_, v___x_8_);
v___x_10_ = lean_usize_to_uint64(v___x_9_);
return v___x_10_;
}
case 6:
{
goto v___jp_2_;
}
case 7:
{
goto v___jp_2_;
}
case 8:
{
size_t v___x_11_; size_t v___x_12_; size_t v___x_13_; uint64_t v___x_14_; 
v___x_11_ = lean_ptr_addr(v_e_1_);
v___x_12_ = ((size_t)3ULL);
v___x_13_ = lean_usize_shift_right(v___x_11_, v___x_12_);
v___x_14_ = lean_usize_to_uint64(v___x_13_);
return v___x_14_;
}
case 10:
{
size_t v___x_15_; size_t v___x_16_; size_t v___x_17_; uint64_t v___x_18_; 
v___x_15_ = lean_ptr_addr(v_e_1_);
v___x_16_ = ((size_t)3ULL);
v___x_17_ = lean_usize_shift_right(v___x_15_, v___x_16_);
v___x_18_ = lean_usize_to_uint64(v___x_17_);
return v___x_18_;
}
case 11:
{
size_t v___x_19_; size_t v___x_20_; size_t v___x_21_; uint64_t v___x_22_; 
v___x_19_ = lean_ptr_addr(v_e_1_);
v___x_20_ = ((size_t)3ULL);
v___x_21_ = lean_usize_shift_right(v___x_19_, v___x_20_);
v___x_22_ = lean_usize_to_uint64(v___x_21_);
return v___x_22_;
}
default: 
{
uint64_t v___x_23_; 
v___x_23_ = l_Lean_Expr_hash(v_e_1_);
return v___x_23_;
}
}
v___jp_2_:
{
size_t v___x_3_; size_t v___x_4_; size_t v___x_5_; uint64_t v___x_6_; 
v___x_3_ = lean_ptr_addr(v_e_1_);
v___x_4_ = ((size_t)3ULL);
v___x_5_ = lean_usize_shift_right(v___x_3_, v___x_4_);
v___x_6_ = lean_usize_to_uint64(v___x_5_);
return v___x_6_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild___boxed(lean_object* v_e_24_){
_start:
{
uint64_t v_res_25_; lean_object* v_r_26_; 
v_res_25_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_e_24_);
lean_dec_ref(v_e_24_);
v_r_26_ = lean_box_uint64(v_res_25_);
return v_r_26_;
}
}
LEAN_EXPORT uint64_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(lean_object* v_e_27_){
_start:
{
lean_object* v_d_29_; lean_object* v_b_30_; 
switch(lean_ptr_tag(v_e_27_))
{
case 5:
{
lean_object* v_fn_34_; lean_object* v_arg_35_; uint64_t v___x_36_; uint64_t v___x_37_; uint64_t v___x_38_; 
v_fn_34_ = lean_ctor_get(v_e_27_, 0);
v_arg_35_ = lean_ctor_get(v_e_27_, 1);
v___x_36_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_fn_34_);
v___x_37_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_arg_35_);
v___x_38_ = lean_uint64_mix_hash(v___x_36_, v___x_37_);
return v___x_38_;
}
case 6:
{
lean_object* v_binderType_39_; lean_object* v_body_40_; 
v_binderType_39_ = lean_ctor_get(v_e_27_, 1);
v_body_40_ = lean_ctor_get(v_e_27_, 2);
v_d_29_ = v_binderType_39_;
v_b_30_ = v_body_40_;
goto v___jp_28_;
}
case 7:
{
lean_object* v_binderType_41_; lean_object* v_body_42_; 
v_binderType_41_ = lean_ctor_get(v_e_27_, 1);
v_body_42_ = lean_ctor_get(v_e_27_, 2);
v_d_29_ = v_binderType_41_;
v_b_30_ = v_body_42_;
goto v___jp_28_;
}
case 8:
{
lean_object* v_type_43_; lean_object* v_value_44_; lean_object* v_body_45_; uint8_t v_nondep_46_; uint64_t v___y_48_; 
v_type_43_ = lean_ctor_get(v_e_27_, 1);
v_value_44_ = lean_ctor_get(v_e_27_, 2);
v_body_45_ = lean_ctor_get(v_e_27_, 3);
v_nondep_46_ = lean_ctor_get_uint8(v_e_27_, sizeof(void*)*4 + 8);
if (v_nondep_46_ == 0)
{
uint64_t v___x_55_; 
v___x_55_ = 19ULL;
v___y_48_ = v___x_55_;
goto v___jp_47_;
}
else
{
uint64_t v___x_56_; 
v___x_56_ = 17ULL;
v___y_48_ = v___x_56_;
goto v___jp_47_;
}
v___jp_47_:
{
uint64_t v___x_49_; uint64_t v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; uint64_t v___x_53_; uint64_t v___x_54_; 
v___x_49_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_type_43_);
v___x_50_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_value_44_);
v___x_51_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_body_45_);
v___x_52_ = lean_uint64_mix_hash(v___x_50_, v___x_51_);
v___x_53_ = lean_uint64_mix_hash(v___x_49_, v___x_52_);
v___x_54_ = lean_uint64_mix_hash(v___y_48_, v___x_53_);
return v___x_54_;
}
}
case 10:
{
lean_object* v_expr_57_; uint64_t v___x_58_; uint64_t v___x_59_; uint64_t v___x_60_; 
v_expr_57_ = lean_ctor_get(v_e_27_, 1);
v___x_58_ = 13ULL;
v___x_59_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_expr_57_);
v___x_60_ = lean_uint64_mix_hash(v___x_58_, v___x_59_);
return v___x_60_;
}
case 11:
{
lean_object* v_typeName_61_; lean_object* v_idx_62_; lean_object* v_struct_63_; uint64_t v___y_65_; 
v_typeName_61_ = lean_ctor_get(v_e_27_, 0);
v_idx_62_ = lean_ctor_get(v_e_27_, 1);
v_struct_63_ = lean_ctor_get(v_e_27_, 2);
if (lean_obj_tag(v_typeName_61_) == 0)
{
uint64_t v___x_70_; 
v___x_70_ = 1723ULL;
v___y_65_ = v___x_70_;
goto v___jp_64_;
}
else
{
uint64_t v_hash_71_; 
v_hash_71_ = lean_ctor_get_uint64(v_typeName_61_, sizeof(void*)*2);
v___y_65_ = v_hash_71_;
goto v___jp_64_;
}
v___jp_64_:
{
uint64_t v___x_66_; uint64_t v___x_67_; uint64_t v___x_68_; uint64_t v___x_69_; 
v___x_66_ = lean_uint64_of_nat(v_idx_62_);
v___x_67_ = lean_uint64_mix_hash(v___y_65_, v___x_66_);
v___x_68_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_struct_63_);
v___x_69_ = lean_uint64_mix_hash(v___x_67_, v___x_68_);
return v___x_69_;
}
}
default: 
{
uint64_t v___x_72_; 
v___x_72_ = l_Lean_Expr_hash(v_e_27_);
return v___x_72_;
}
}
v___jp_28_:
{
uint64_t v___x_31_; uint64_t v___x_32_; uint64_t v___x_33_; 
v___x_31_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_d_29_);
v___x_32_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_hashChild(v_b_30_);
v___x_33_ = lean_uint64_mix_hash(v___x_31_, v___x_32_);
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash___boxed(lean_object* v_e_73_){
_start:
{
uint64_t v_res_74_; lean_object* v_r_75_; 
v_res_74_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_73_);
lean_dec_ref(v_e_73_);
v_r_75_ = lean_box_uint64(v_res_74_);
return v_r_75_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(lean_object* v_e_u2081_76_, lean_object* v_e_u2082_77_){
_start:
{
switch(lean_ptr_tag(v_e_u2081_76_))
{
case 5:
{
if (lean_ptr_tag(v_e_u2082_77_) == 5)
{
lean_object* v_fn_78_; lean_object* v_arg_79_; lean_object* v_fn_80_; lean_object* v_arg_81_; size_t v___x_82_; size_t v___x_83_; uint8_t v___x_84_; 
v_fn_78_ = lean_ctor_get(v_e_u2081_76_, 0);
v_arg_79_ = lean_ctor_get(v_e_u2081_76_, 1);
v_fn_80_ = lean_ctor_get(v_e_u2082_77_, 0);
v_arg_81_ = lean_ctor_get(v_e_u2082_77_, 1);
v___x_82_ = lean_ptr_addr(v_fn_78_);
v___x_83_ = lean_ptr_addr(v_fn_80_);
v___x_84_ = lean_usize_dec_eq(v___x_82_, v___x_83_);
if (v___x_84_ == 0)
{
return v___x_84_;
}
else
{
size_t v___x_85_; size_t v___x_86_; uint8_t v___x_87_; 
v___x_85_ = lean_ptr_addr(v_arg_79_);
v___x_86_ = lean_ptr_addr(v_arg_81_);
v___x_87_ = lean_usize_dec_eq(v___x_85_, v___x_86_);
return v___x_87_;
}
}
else
{
uint8_t v___x_88_; 
v___x_88_ = 0;
return v___x_88_;
}
}
case 6:
{
if (lean_ptr_tag(v_e_u2082_77_) == 6)
{
lean_object* v_binderType_89_; lean_object* v_body_90_; lean_object* v_binderType_91_; lean_object* v_body_92_; size_t v___x_93_; size_t v___x_94_; uint8_t v___x_95_; 
v_binderType_89_ = lean_ctor_get(v_e_u2081_76_, 1);
v_body_90_ = lean_ctor_get(v_e_u2081_76_, 2);
v_binderType_91_ = lean_ctor_get(v_e_u2082_77_, 1);
v_body_92_ = lean_ctor_get(v_e_u2082_77_, 2);
v___x_93_ = lean_ptr_addr(v_binderType_89_);
v___x_94_ = lean_ptr_addr(v_binderType_91_);
v___x_95_ = lean_usize_dec_eq(v___x_93_, v___x_94_);
if (v___x_95_ == 0)
{
return v___x_95_;
}
else
{
size_t v___x_96_; size_t v___x_97_; uint8_t v___x_98_; 
v___x_96_ = lean_ptr_addr(v_body_90_);
v___x_97_ = lean_ptr_addr(v_body_92_);
v___x_98_ = lean_usize_dec_eq(v___x_96_, v___x_97_);
return v___x_98_;
}
}
else
{
uint8_t v___x_99_; 
v___x_99_ = 0;
return v___x_99_;
}
}
case 7:
{
if (lean_ptr_tag(v_e_u2082_77_) == 7)
{
lean_object* v_binderType_100_; lean_object* v_body_101_; lean_object* v_binderType_102_; lean_object* v_body_103_; size_t v___x_104_; size_t v___x_105_; uint8_t v___x_106_; 
v_binderType_100_ = lean_ctor_get(v_e_u2081_76_, 1);
v_body_101_ = lean_ctor_get(v_e_u2081_76_, 2);
v_binderType_102_ = lean_ctor_get(v_e_u2082_77_, 1);
v_body_103_ = lean_ctor_get(v_e_u2082_77_, 2);
v___x_104_ = lean_ptr_addr(v_binderType_100_);
v___x_105_ = lean_ptr_addr(v_binderType_102_);
v___x_106_ = lean_usize_dec_eq(v___x_104_, v___x_105_);
if (v___x_106_ == 0)
{
return v___x_106_;
}
else
{
size_t v___x_107_; size_t v___x_108_; uint8_t v___x_109_; 
v___x_107_ = lean_ptr_addr(v_body_101_);
v___x_108_ = lean_ptr_addr(v_body_103_);
v___x_109_ = lean_usize_dec_eq(v___x_107_, v___x_108_);
return v___x_109_;
}
}
else
{
uint8_t v___x_110_; 
v___x_110_ = 0;
return v___x_110_;
}
}
case 8:
{
if (lean_ptr_tag(v_e_u2082_77_) == 8)
{
lean_object* v_type_111_; lean_object* v_value_112_; lean_object* v_body_113_; uint8_t v_nondep_114_; lean_object* v_type_115_; lean_object* v_value_116_; lean_object* v_body_117_; uint8_t v_nondep_118_; 
v_type_111_ = lean_ctor_get(v_e_u2081_76_, 1);
v_value_112_ = lean_ctor_get(v_e_u2081_76_, 2);
v_body_113_ = lean_ctor_get(v_e_u2081_76_, 3);
v_nondep_114_ = lean_ctor_get_uint8(v_e_u2081_76_, sizeof(void*)*4 + 8);
v_type_115_ = lean_ctor_get(v_e_u2082_77_, 1);
v_value_116_ = lean_ctor_get(v_e_u2082_77_, 2);
v_body_117_ = lean_ctor_get(v_e_u2082_77_, 3);
v_nondep_118_ = lean_ctor_get_uint8(v_e_u2082_77_, sizeof(void*)*4 + 8);
if (v_nondep_118_ == 0)
{
if (v_nondep_114_ == 0)
{
goto v___jp_119_;
}
else
{
return v_nondep_118_;
}
}
else
{
if (v_nondep_114_ == 0)
{
return v_nondep_114_;
}
else
{
goto v___jp_119_;
}
}
v___jp_119_:
{
size_t v___x_120_; size_t v___x_121_; uint8_t v___x_122_; 
v___x_120_ = lean_ptr_addr(v_type_111_);
v___x_121_ = lean_ptr_addr(v_type_115_);
v___x_122_ = lean_usize_dec_eq(v___x_120_, v___x_121_);
if (v___x_122_ == 0)
{
return v___x_122_;
}
else
{
size_t v___x_123_; size_t v___x_124_; uint8_t v___x_125_; 
v___x_123_ = lean_ptr_addr(v_value_112_);
v___x_124_ = lean_ptr_addr(v_value_116_);
v___x_125_ = lean_usize_dec_eq(v___x_123_, v___x_124_);
if (v___x_125_ == 0)
{
return v___x_125_;
}
else
{
size_t v___x_126_; size_t v___x_127_; uint8_t v___x_128_; 
v___x_126_ = lean_ptr_addr(v_body_113_);
v___x_127_ = lean_ptr_addr(v_body_117_);
v___x_128_ = lean_usize_dec_eq(v___x_126_, v___x_127_);
return v___x_128_;
}
}
}
}
else
{
uint8_t v___x_129_; 
v___x_129_ = 0;
return v___x_129_;
}
}
case 10:
{
if (lean_ptr_tag(v_e_u2082_77_) == 10)
{
lean_object* v_data_130_; lean_object* v_expr_131_; lean_object* v_data_132_; lean_object* v_expr_133_; size_t v___x_134_; size_t v___x_135_; uint8_t v___x_136_; 
v_data_130_ = lean_ctor_get(v_e_u2081_76_, 0);
v_expr_131_ = lean_ctor_get(v_e_u2081_76_, 1);
v_data_132_ = lean_ctor_get(v_e_u2082_77_, 0);
v_expr_133_ = lean_ctor_get(v_e_u2082_77_, 1);
v___x_134_ = lean_ptr_addr(v_expr_131_);
v___x_135_ = lean_ptr_addr(v_expr_133_);
v___x_136_ = lean_usize_dec_eq(v___x_134_, v___x_135_);
if (v___x_136_ == 0)
{
return v___x_136_;
}
else
{
uint8_t v___x_137_; 
v___x_137_ = l_Lean_KVMap_eqv(v_data_130_, v_data_132_);
return v___x_137_;
}
}
else
{
uint8_t v___x_138_; 
v___x_138_ = 0;
return v___x_138_;
}
}
case 11:
{
if (lean_ptr_tag(v_e_u2082_77_) == 11)
{
lean_object* v_typeName_139_; lean_object* v_idx_140_; lean_object* v_struct_141_; lean_object* v_typeName_142_; lean_object* v_idx_143_; lean_object* v_struct_144_; uint8_t v___x_145_; 
v_typeName_139_ = lean_ctor_get(v_e_u2081_76_, 0);
v_idx_140_ = lean_ctor_get(v_e_u2081_76_, 1);
v_struct_141_ = lean_ctor_get(v_e_u2081_76_, 2);
v_typeName_142_ = lean_ctor_get(v_e_u2082_77_, 0);
v_idx_143_ = lean_ctor_get(v_e_u2082_77_, 1);
v_struct_144_ = lean_ctor_get(v_e_u2082_77_, 2);
v___x_145_ = lean_name_eq(v_typeName_139_, v_typeName_142_);
if (v___x_145_ == 0)
{
return v___x_145_;
}
else
{
uint8_t v___x_146_; 
v___x_146_ = lean_nat_dec_eq(v_idx_140_, v_idx_143_);
if (v___x_146_ == 0)
{
return v___x_146_;
}
else
{
size_t v___x_147_; size_t v___x_148_; uint8_t v___x_149_; 
v___x_147_ = lean_ptr_addr(v_struct_141_);
v___x_148_ = lean_ptr_addr(v_struct_144_);
v___x_149_ = lean_usize_dec_eq(v___x_147_, v___x_148_);
return v___x_149_;
}
}
}
else
{
uint8_t v___x_150_; 
v___x_150_ = 0;
return v___x_150_;
}
}
default: 
{
uint8_t v___x_151_; 
v___x_151_ = lean_expr_eqv(v_e_u2081_76_, v_e_u2082_77_);
return v___x_151_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq___boxed(lean_object* v_e_u2081_152_, lean_object* v_e_u2082_153_){
_start:
{
uint8_t v_res_154_; lean_object* v_r_155_; 
v_res_154_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_e_u2081_152_, v_e_u2082_153_);
lean_dec_ref(v_e_u2082_153_);
lean_dec_ref(v_e_u2081_152_);
v_r_155_ = lean_box(v_res_154_);
return v_r_155_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_isGrindGadget(lean_object* v_declName_173_){
_start:
{
lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_174_ = ((lean_object*)(l_Lean_Meta_Sym_isGrindGadget___closed__3));
v___x_175_ = lean_name_eq(v_declName_173_, v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; uint8_t v___x_177_; 
v___x_176_ = ((lean_object*)(l_Lean_Meta_Sym_isGrindGadget___closed__5));
v___x_177_ = lean_name_eq(v_declName_173_, v___x_176_);
if (v___x_177_ == 0)
{
lean_object* v___x_178_; uint8_t v___x_179_; 
v___x_178_ = ((lean_object*)(l_Lean_Meta_Sym_isGrindGadget___closed__7));
v___x_179_ = lean_name_eq(v_declName_173_, v___x_178_);
return v___x_179_;
}
else
{
return v___x_177_;
}
}
else
{
return v___x_175_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isGrindGadget___boxed(lean_object* v_declName_180_){
_start:
{
uint8_t v_res_181_; lean_object* v_r_182_; 
v_res_181_ = l_Lean_Meta_Sym_isGrindGadget(v_declName_180_);
lean_dec(v_declName_180_);
v_r_182_ = lean_box(v_res_181_);
return v_r_182_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_isUnfoldReducibleCandidate(lean_object* v_env_183_, lean_object* v_declName_184_){
_start:
{
uint8_t v___x_185_; 
lean_inc(v_declName_184_);
v___x_185_ = l_Lean_getReducibilityStatusCore(v_env_183_, v_declName_184_);
if (v___x_185_ == 0)
{
uint8_t v___x_186_; 
v___x_186_ = l_Lean_Meta_Sym_isGrindGadget(v_declName_184_);
if (v___x_186_ == 0)
{
uint8_t v___x_187_; 
v___x_187_ = l_Lean_Environment_isProjectionFn(v_env_183_, v_declName_184_);
if (v___x_187_ == 0)
{
uint8_t v___x_188_; 
v___x_188_ = 1;
return v___x_188_;
}
else
{
return v___x_186_;
}
}
else
{
uint8_t v___x_189_; 
lean_dec(v_declName_184_);
v___x_189_ = 0;
return v___x_189_;
}
}
else
{
uint8_t v___x_190_; 
lean_dec(v_declName_184_);
v___x_190_ = 0;
return v___x_190_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_isUnfoldReducibleCandidate___boxed(lean_object* v_env_191_, lean_object* v_declName_192_){
_start:
{
uint8_t v_res_193_; lean_object* v_r_194_; 
v_res_193_ = l_Lean_Meta_Sym_isUnfoldReducibleCandidate(v_env_191_, v_declName_192_);
lean_dec_ref(v_env_191_);
v_r_194_ = lean_box(v_res_193_);
return v_r_194_;
}
}
LEAN_EXPORT uint64_t l_Lean_Meta_Sym_instHashableAlphaKey___private__1(lean_object* v_k_195_){
_start:
{
uint64_t v___x_196_; 
v___x_196_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_k_195_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instHashableAlphaKey___private__1___boxed(lean_object* v_k_197_){
_start:
{
uint64_t v_res_198_; lean_object* v_r_199_; 
v_res_198_ = l_Lean_Meta_Sym_instHashableAlphaKey___private__1(v_k_197_);
lean_dec_ref(v_k_197_);
v_r_199_ = lean_box_uint64(v_res_198_);
return v_r_199_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_instBEqAlphaKey___private__1(lean_object* v_k_u2081_202_, lean_object* v_k_u2082_203_){
_start:
{
uint8_t v___x_204_; 
v___x_204_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_u2081_202_, v_k_u2082_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_instBEqAlphaKey___private__1___boxed(lean_object* v_k_u2081_205_, lean_object* v_k_u2082_206_){
_start:
{
uint8_t v_res_207_; lean_object* v_r_208_; 
v_res_207_ = l_Lean_Meta_Sym_instBEqAlphaKey___private__1(v_k_u2081_205_, v_k_u2082_206_);
lean_dec_ref(v_k_u2082_206_);
lean_dec_ref(v_k_u2081_205_);
v_r_208_ = lean_box(v_res_207_);
return v_r_208_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_isReducible(lean_object* v_ctx_211_, lean_object* v_declName_212_){
_start:
{
uint8_t v_checkReducible_213_; 
v_checkReducible_213_ = lean_ctor_get_uint8(v_ctx_211_, sizeof(void*)*1);
if (v_checkReducible_213_ == 0)
{
lean_dec(v_declName_212_);
return v_checkReducible_213_;
}
else
{
lean_object* v_env_214_; uint8_t v___x_215_; 
v_env_214_ = lean_ctor_get(v_ctx_211_, 0);
v___x_215_ = l_Lean_Meta_Sym_isUnfoldReducibleCandidate(v_env_214_, v_declName_212_);
return v___x_215_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_isReducible___boxed(lean_object* v_ctx_216_, lean_object* v_declName_217_){
_start:
{
uint8_t v_res_218_; lean_object* v_r_219_; 
v_res_218_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_isReducible(v_ctx_216_, v_declName_217_);
lean_dec_ref(v_ctx_216_);
v_r_219_ = lean_box(v_res_218_);
return v_r_219_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__2(void){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_223_ = lean_box(0);
v___x_224_ = ((lean_object*)(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__1));
v___x_225_ = l_Lean_mkConst(v___x_224_, v___x_223_);
return v___x_225_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy(void){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = lean_obj_once(&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__2, &l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__2_once, _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy___closed__2);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(lean_object* v_keys_227_, lean_object* v_i_228_, lean_object* v_k_229_, lean_object* v_k_u2080_230_){
_start:
{
lean_object* v___x_231_; uint8_t v___x_232_; 
v___x_231_ = lean_array_get_size(v_keys_227_);
v___x_232_ = lean_nat_dec_lt(v_i_228_, v___x_231_);
if (v___x_232_ == 0)
{
lean_dec(v_i_228_);
lean_inc_ref(v_k_u2080_230_);
return v_k_u2080_230_;
}
else
{
lean_object* v_k_x27_233_; uint8_t v___x_234_; 
v_k_x27_233_ = lean_array_fget_borrowed(v_keys_227_, v_i_228_);
v___x_234_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_229_, v_k_x27_233_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_235_ = lean_unsigned_to_nat(1u);
v___x_236_ = lean_nat_add(v_i_228_, v___x_235_);
lean_dec(v_i_228_);
v_i_228_ = v___x_236_;
goto _start;
}
else
{
lean_dec(v_i_228_);
lean_inc(v_k_x27_233_);
return v_k_x27_233_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg___boxed(lean_object* v_keys_238_, lean_object* v_i_239_, lean_object* v_k_240_, lean_object* v_k_u2080_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_keys_238_, v_i_239_, v_k_240_, v_k_u2080_241_);
lean_dec_ref(v_k_u2080_241_);
lean_dec_ref(v_k_240_);
lean_dec_ref(v_keys_238_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(lean_object* v_x_243_, size_t v_x_244_, lean_object* v_x_245_, lean_object* v_x_246_){
_start:
{
if (lean_ptr_tag(v_x_243_) == 0)
{
lean_object* v_es_247_; lean_object* v___x_248_; size_t v___x_249_; size_t v___x_250_; lean_object* v_j_251_; lean_object* v___x_252_; 
v_es_247_ = lean_ctor_get(v_x_243_, 0);
v___x_248_ = lean_box(2);
v___x_249_ = ((size_t)31ULL);
v___x_250_ = lean_usize_land(v_x_244_, v___x_249_);
v_j_251_ = lean_usize_to_nat(v___x_250_);
v___x_252_ = lean_array_get_borrowed(v___x_248_, v_es_247_, v_j_251_);
lean_dec(v_j_251_);
switch(lean_obj_tag(v___x_252_))
{
case 0:
{
lean_object* v_key_253_; uint8_t v___x_254_; 
v_key_253_ = lean_ctor_get(v___x_252_, 0);
v___x_254_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_245_, v_key_253_);
if (v___x_254_ == 0)
{
lean_inc_ref(v_x_246_);
return v_x_246_;
}
else
{
lean_inc(v_key_253_);
return v_key_253_;
}
}
case 1:
{
lean_object* v_node_255_; size_t v___x_256_; size_t v___x_257_; 
v_node_255_ = lean_ctor_get(v___x_252_, 0);
v___x_256_ = ((size_t)5ULL);
v___x_257_ = lean_usize_shift_right(v_x_244_, v___x_256_);
v_x_243_ = v_node_255_;
v_x_244_ = v___x_257_;
goto _start;
}
default: 
{
lean_inc_ref(v_x_246_);
return v_x_246_;
}
}
}
else
{
lean_object* v_ks_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v_ks_259_ = lean_ctor_get(v_x_243_, 0);
v___x_260_ = lean_unsigned_to_nat(0u);
v___x_261_ = l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_ks_259_, v___x_260_, v_x_245_, v_x_246_);
return v___x_261_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg___boxed(lean_object* v_x_262_, lean_object* v_x_263_, lean_object* v_x_264_, lean_object* v_x_265_){
_start:
{
size_t v_x_1478__boxed_266_; lean_object* v_res_267_; 
v_x_1478__boxed_266_ = lean_unbox_usize(v_x_263_);
lean_dec(v_x_263_);
v_res_267_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_x_262_, v_x_1478__boxed_266_, v_x_264_, v_x_265_);
lean_dec_ref(v_x_265_);
lean_dec_ref(v_x_264_);
lean_dec_ref(v_x_262_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10___redArg(lean_object* v_x_268_, lean_object* v_x_269_, lean_object* v_x_270_, lean_object* v_x_271_){
_start:
{
lean_object* v_ks_272_; lean_object* v_vs_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_297_; 
v_ks_272_ = lean_ctor_get(v_x_268_, 0);
v_vs_273_ = lean_ctor_get(v_x_268_, 1);
v_isSharedCheck_297_ = !lean_is_exclusive(v_x_268_);
if (v_isSharedCheck_297_ == 0)
{
v___x_275_ = v_x_268_;
v_isShared_276_ = v_isSharedCheck_297_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_vs_273_);
lean_inc(v_ks_272_);
lean_dec(v_x_268_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_297_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_277_; uint8_t v___x_278_; 
v___x_277_ = lean_array_get_size(v_ks_272_);
v___x_278_ = lean_nat_dec_lt(v_x_269_, v___x_277_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_282_; 
lean_dec(v_x_269_);
v___x_279_ = lean_array_push(v_ks_272_, v_x_270_);
v___x_280_ = lean_array_push(v_vs_273_, v_x_271_);
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 1, v___x_280_);
lean_ctor_set(v___x_275_, 0, v___x_279_);
v___x_282_ = v___x_275_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v___x_280_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
else
{
lean_object* v_k_x27_284_; uint8_t v___x_285_; 
v_k_x27_284_ = lean_array_fget_borrowed(v_ks_272_, v_x_269_);
v___x_285_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_270_, v_k_x27_284_);
if (v___x_285_ == 0)
{
lean_object* v___x_287_; 
if (v_isShared_276_ == 0)
{
v___x_287_ = v___x_275_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v_ks_272_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v_vs_273_);
v___x_287_ = v_reuseFailAlloc_291_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = lean_unsigned_to_nat(1u);
v___x_289_ = lean_nat_add(v_x_269_, v___x_288_);
lean_dec(v_x_269_);
v_x_268_ = v___x_287_;
v_x_269_ = v___x_289_;
goto _start;
}
}
else
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_292_ = lean_array_fset(v_ks_272_, v_x_269_, v_x_270_);
v___x_293_ = lean_array_fset(v_vs_273_, v_x_269_, v_x_271_);
lean_dec(v_x_269_);
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 1, v___x_293_);
lean_ctor_set(v___x_275_, 0, v___x_292_);
v___x_295_ = v___x_275_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_292_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v___x_293_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8___redArg(lean_object* v_n_298_, lean_object* v_k_299_, lean_object* v_v_300_){
_start:
{
lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_301_ = lean_unsigned_to_nat(0u);
v___x_302_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10___redArg(v_n_298_, v___x_301_, v_k_299_, v_v_300_);
return v___x_302_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(lean_object* v_x_304_, size_t v_x_305_, size_t v_x_306_, lean_object* v_x_307_, lean_object* v_x_308_){
_start:
{
if (lean_ptr_tag(v_x_304_) == 0)
{
lean_object* v_es_309_; size_t v___x_310_; size_t v___x_311_; lean_object* v_j_312_; lean_object* v___x_313_; uint8_t v___x_314_; 
v_es_309_ = lean_ctor_get(v_x_304_, 0);
v___x_310_ = ((size_t)31ULL);
v___x_311_ = lean_usize_land(v_x_305_, v___x_310_);
v_j_312_ = lean_usize_to_nat(v___x_311_);
v___x_313_ = lean_array_get_size(v_es_309_);
v___x_314_ = lean_nat_dec_lt(v_j_312_, v___x_313_);
if (v___x_314_ == 0)
{
lean_dec(v_j_312_);
lean_dec(v_x_308_);
lean_dec_ref(v_x_307_);
return v_x_304_;
}
else
{
lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_354_; 
lean_inc_ref(v_es_309_);
v_isSharedCheck_354_ = !lean_is_exclusive(v_x_304_);
if (v_isSharedCheck_354_ == 0)
{
lean_object* v_unused_355_; 
v_unused_355_ = lean_ctor_get(v_x_304_, 0);
lean_dec(v_unused_355_);
v___x_316_ = v_x_304_;
v_isShared_317_ = v_isSharedCheck_354_;
goto v_resetjp_315_;
}
else
{
lean_dec(v_x_304_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_354_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v_xs_318_; lean_object* v_v_319_; lean_object* v___x_320_; lean_object* v_xs_x27_321_; lean_object* v___y_323_; 
v_xs_318_ = lean_ensure_exclusive_array(v_es_309_);
v_v_319_ = lean_array_fget_borrowed(v_xs_318_, v_j_312_);
v___x_320_ = lean_box(0);
v_xs_x27_321_ = lean_array_fset_exclusive_no_dec(v_xs_318_, v_j_312_, v___x_320_);
switch(lean_obj_tag(v_v_319_))
{
case 0:
{
lean_object* v_key_328_; lean_object* v_val_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_339_; 
v_key_328_ = lean_ctor_get(v_v_319_, 0);
v_val_329_ = lean_ctor_get(v_v_319_, 1);
v_isSharedCheck_339_ = !lean_is_exclusive(v_v_319_);
if (v_isSharedCheck_339_ == 0)
{
v___x_331_ = v_v_319_;
v_isShared_332_ = v_isSharedCheck_339_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_val_329_);
lean_inc(v_key_328_);
lean_dec(v_v_319_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_339_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
uint8_t v___x_333_; 
v___x_333_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_307_, v_key_328_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; lean_object* v___x_335_; 
lean_del_object(v___x_331_);
v___x_334_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_328_, v_val_329_, v_x_307_, v_x_308_);
v___x_335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
v___y_323_ = v___x_335_;
goto v___jp_322_;
}
else
{
lean_object* v___x_337_; 
lean_dec(v_val_329_);
lean_dec(v_key_328_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 1, v_x_308_);
lean_ctor_set(v___x_331_, 0, v_x_307_);
v___x_337_ = v___x_331_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_x_307_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_x_308_);
v___x_337_ = v_reuseFailAlloc_338_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
v___y_323_ = v___x_337_;
goto v___jp_322_;
}
}
}
}
case 1:
{
lean_object* v_node_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_352_; 
v_node_340_ = lean_ctor_get(v_v_319_, 0);
v_isSharedCheck_352_ = !lean_is_exclusive(v_v_319_);
if (v_isSharedCheck_352_ == 0)
{
v___x_342_ = v_v_319_;
v_isShared_343_ = v_isSharedCheck_352_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_node_340_);
lean_dec(v_v_319_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_352_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
size_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; lean_object* v___x_348_; lean_object* v___x_350_; 
v___x_344_ = ((size_t)5ULL);
v___x_345_ = lean_usize_shift_right(v_x_305_, v___x_344_);
v___x_346_ = ((size_t)1ULL);
v___x_347_ = lean_usize_add(v_x_306_, v___x_346_);
v___x_348_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_node_340_, v___x_345_, v___x_347_, v_x_307_, v_x_308_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 0, v___x_348_);
v___x_350_ = v___x_342_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v___x_348_);
v___x_350_ = v_reuseFailAlloc_351_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
v___y_323_ = v___x_350_;
goto v___jp_322_;
}
}
}
default: 
{
lean_object* v___x_353_; 
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v_x_307_);
lean_ctor_set(v___x_353_, 1, v_x_308_);
v___y_323_ = v___x_353_;
goto v___jp_322_;
}
}
v___jp_322_:
{
lean_object* v___x_324_; lean_object* v___x_326_; 
v___x_324_ = lean_array_fset(v_xs_x27_321_, v_j_312_, v___y_323_);
lean_dec(v_j_312_);
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 0, v___x_324_);
v___x_326_ = v___x_316_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_324_);
v___x_326_ = v_reuseFailAlloc_327_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
return v___x_326_;
}
}
}
}
}
else
{
lean_object* v_ks_356_; lean_object* v_vs_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_375_; 
v_ks_356_ = lean_ctor_get(v_x_304_, 0);
v_vs_357_ = lean_ctor_get(v_x_304_, 1);
v_isSharedCheck_375_ = !lean_is_exclusive(v_x_304_);
if (v_isSharedCheck_375_ == 0)
{
v___x_359_ = v_x_304_;
v_isShared_360_ = v_isSharedCheck_375_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_vs_357_);
lean_inc(v_ks_356_);
lean_dec(v_x_304_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_375_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_362_; 
if (v_isShared_360_ == 0)
{
v___x_362_ = v___x_359_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_ks_356_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v_vs_357_);
v___x_362_ = v_reuseFailAlloc_374_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
lean_object* v_newNode_363_; size_t v___x_364_; uint8_t v___x_365_; 
v_newNode_363_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8___redArg(v___x_362_, v_x_307_, v_x_308_);
v___x_364_ = ((size_t)7ULL);
v___x_365_ = lean_usize_dec_le(v___x_364_, v_x_306_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v___x_368_; 
v___x_366_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_363_);
v___x_367_ = lean_unsigned_to_nat(4u);
v___x_368_ = lean_nat_dec_lt(v___x_366_, v___x_367_);
lean_dec(v___x_366_);
if (v___x_368_ == 0)
{
lean_object* v_ks_369_; lean_object* v_vs_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v_ks_369_ = lean_ctor_get(v_newNode_363_, 0);
lean_inc_ref(v_ks_369_);
v_vs_370_ = lean_ctor_get(v_newNode_363_, 1);
lean_inc_ref(v_vs_370_);
lean_dec_ref(v_newNode_363_);
v___x_371_ = lean_unsigned_to_nat(0u);
v___x_372_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0);
v___x_373_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg(v_x_306_, v_ks_369_, v_vs_370_, v___x_371_, v___x_372_);
lean_dec_ref(v_vs_370_);
lean_dec_ref(v_ks_369_);
return v___x_373_;
}
else
{
return v_newNode_363_;
}
}
else
{
return v_newNode_363_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg(size_t v_depth_376_, lean_object* v_keys_377_, lean_object* v_vals_378_, lean_object* v_i_379_, lean_object* v_entries_380_){
_start:
{
lean_object* v___x_381_; uint8_t v___x_382_; 
v___x_381_ = lean_array_get_size(v_keys_377_);
v___x_382_ = lean_nat_dec_lt(v_i_379_, v___x_381_);
if (v___x_382_ == 0)
{
lean_dec(v_i_379_);
return v_entries_380_;
}
else
{
lean_object* v_k_383_; lean_object* v_v_384_; uint64_t v___x_385_; size_t v_h_386_; size_t v___x_387_; lean_object* v___x_388_; size_t v___x_389_; size_t v___x_390_; size_t v___x_391_; size_t v_h_392_; lean_object* v___x_393_; lean_object* v___x_394_; 
v_k_383_ = lean_array_fget_borrowed(v_keys_377_, v_i_379_);
v_v_384_ = lean_array_fget_borrowed(v_vals_378_, v_i_379_);
v___x_385_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_k_383_);
v_h_386_ = lean_uint64_to_usize(v___x_385_);
v___x_387_ = ((size_t)5ULL);
v___x_388_ = lean_unsigned_to_nat(1u);
v___x_389_ = ((size_t)1ULL);
v___x_390_ = lean_usize_sub(v_depth_376_, v___x_389_);
v___x_391_ = lean_usize_mul(v___x_387_, v___x_390_);
v_h_392_ = lean_usize_shift_right(v_h_386_, v___x_391_);
v___x_393_ = lean_nat_add(v_i_379_, v___x_388_);
lean_dec(v_i_379_);
lean_inc(v_v_384_);
lean_inc(v_k_383_);
v___x_394_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_entries_380_, v_h_392_, v_depth_376_, v_k_383_, v_v_384_);
v_i_379_ = v___x_393_;
v_entries_380_ = v___x_394_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg___boxed(lean_object* v_depth_396_, lean_object* v_keys_397_, lean_object* v_vals_398_, lean_object* v_i_399_, lean_object* v_entries_400_){
_start:
{
size_t v_depth_boxed_401_; lean_object* v_res_402_; 
v_depth_boxed_401_ = lean_unbox_usize(v_depth_396_);
lean_dec(v_depth_396_);
v_res_402_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg(v_depth_boxed_401_, v_keys_397_, v_vals_398_, v_i_399_, v_entries_400_);
lean_dec_ref(v_vals_398_);
lean_dec_ref(v_keys_397_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___boxed(lean_object* v_x_403_, lean_object* v_x_404_, lean_object* v_x_405_, lean_object* v_x_406_, lean_object* v_x_407_){
_start:
{
size_t v_x_1596__boxed_408_; size_t v_x_1597__boxed_409_; lean_object* v_res_410_; 
v_x_1596__boxed_408_ = lean_unbox_usize(v_x_404_);
lean_dec(v_x_404_);
v_x_1597__boxed_409_ = lean_unbox_usize(v_x_405_);
lean_dec(v_x_405_);
v_res_410_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_x_403_, v_x_1596__boxed_408_, v_x_1597__boxed_409_, v_x_406_, v_x_407_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(lean_object* v_x_411_, lean_object* v_x_412_, lean_object* v_x_413_){
_start:
{
uint64_t v___x_414_; size_t v___x_415_; size_t v___x_416_; lean_object* v___x_417_; 
v___x_414_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_x_412_);
v___x_415_ = lean_uint64_to_usize(v___x_414_);
v___x_416_ = ((size_t)1ULL);
v___x_417_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_x_411_, v___x_415_, v___x_416_, v_x_412_, v_x_413_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4___redArg(lean_object* v_a_418_, lean_object* v_b_419_, lean_object* v_x_420_){
_start:
{
if (!lean_is_scalar(v_x_420_))
{
lean_object* v_key_421_; lean_object* v_value_422_; lean_object* v_tail_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_437_; 
v_key_421_ = lean_ctor_get(v_x_420_, 0);
v_value_422_ = lean_ctor_get(v_x_420_, 1);
v_tail_423_ = lean_ctor_get(v_x_420_, 2);
v_isSharedCheck_437_ = !lean_is_exclusive(v_x_420_);
if (v_isSharedCheck_437_ == 0)
{
v___x_425_ = v_x_420_;
v_isShared_426_ = v_isSharedCheck_437_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_tail_423_);
lean_inc(v_value_422_);
lean_inc(v_key_421_);
lean_dec(v_x_420_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_437_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
size_t v___x_427_; size_t v___x_428_; uint8_t v___x_429_; 
v___x_427_ = lean_ptr_addr(v_key_421_);
v___x_428_ = lean_ptr_addr(v_a_418_);
v___x_429_ = lean_usize_dec_eq(v___x_427_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; lean_object* v___x_432_; 
v___x_430_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4___redArg(v_a_418_, v_b_419_, v_tail_423_);
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 2, v___x_430_);
v___x_432_ = v___x_425_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_key_421_);
lean_ctor_set(v_reuseFailAlloc_433_, 1, v_value_422_);
lean_ctor_set(v_reuseFailAlloc_433_, 2, v___x_430_);
v___x_432_ = v_reuseFailAlloc_433_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
return v___x_432_;
}
}
else
{
lean_object* v___x_435_; 
lean_dec(v_value_422_);
lean_dec(v_key_421_);
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 1, v_b_419_);
lean_ctor_set(v___x_425_, 0, v_a_418_);
v___x_435_ = v___x_425_;
goto v_reusejp_434_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v_a_418_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v_b_419_);
lean_ctor_set(v_reuseFailAlloc_436_, 2, v_tail_423_);
v___x_435_ = v_reuseFailAlloc_436_;
goto v_reusejp_434_;
}
v_reusejp_434_:
{
return v___x_435_;
}
}
}
}
else
{
lean_dec(v_b_419_);
lean_dec_ref(v_a_418_);
return v_x_420_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_438_, lean_object* v_x_439_){
_start:
{
if (!lean_is_scalar(v_x_439_))
{
lean_object* v_key_440_; lean_object* v_value_441_; lean_object* v_tail_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_468_; 
v_key_440_ = lean_ctor_get(v_x_439_, 0);
v_value_441_ = lean_ctor_get(v_x_439_, 1);
v_tail_442_ = lean_ctor_get(v_x_439_, 2);
v_isSharedCheck_468_ = !lean_is_exclusive(v_x_439_);
if (v_isSharedCheck_468_ == 0)
{
v___x_444_ = v_x_439_;
v_isShared_445_ = v_isSharedCheck_468_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_tail_442_);
lean_inc(v_value_441_);
lean_inc(v_key_440_);
lean_dec(v_x_439_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_468_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v___x_446_; size_t v___x_447_; size_t v___x_448_; size_t v___x_449_; uint64_t v___x_450_; uint64_t v___x_451_; uint64_t v___x_452_; uint64_t v_fold_453_; uint64_t v___x_454_; uint64_t v___x_455_; uint64_t v___x_456_; size_t v___x_457_; size_t v___x_458_; size_t v___x_459_; size_t v___x_460_; size_t v___x_461_; lean_object* v___x_462_; lean_object* v___x_464_; 
v___x_446_ = lean_array_get_size(v_x_438_);
v___x_447_ = lean_ptr_addr(v_key_440_);
v___x_448_ = ((size_t)3ULL);
v___x_449_ = lean_usize_shift_right(v___x_447_, v___x_448_);
v___x_450_ = lean_usize_to_uint64(v___x_449_);
v___x_451_ = 32ULL;
v___x_452_ = lean_uint64_shift_right(v___x_450_, v___x_451_);
v_fold_453_ = lean_uint64_xor(v___x_450_, v___x_452_);
v___x_454_ = 16ULL;
v___x_455_ = lean_uint64_shift_right(v_fold_453_, v___x_454_);
v___x_456_ = lean_uint64_xor(v_fold_453_, v___x_455_);
v___x_457_ = lean_uint64_to_usize(v___x_456_);
v___x_458_ = lean_usize_of_nat(v___x_446_);
v___x_459_ = ((size_t)1ULL);
v___x_460_ = lean_usize_sub(v___x_458_, v___x_459_);
v___x_461_ = lean_usize_land(v___x_457_, v___x_460_);
v___x_462_ = lean_array_uget_borrowed(v_x_438_, v___x_461_);
lean_inc(v___x_462_);
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 2, v___x_462_);
v___x_464_ = v___x_444_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v_key_440_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_value_441_);
lean_ctor_set(v_reuseFailAlloc_467_, 2, v___x_462_);
v___x_464_ = v_reuseFailAlloc_467_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
lean_object* v___x_465_; 
v___x_465_ = lean_array_uset(v_x_438_, v___x_461_, v___x_464_);
v_x_438_ = v___x_465_;
v_x_439_ = v_tail_442_;
goto _start;
}
}
}
else
{
return v_x_438_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4___redArg(lean_object* v_i_469_, lean_object* v_source_470_, lean_object* v_target_471_){
_start:
{
lean_object* v___x_472_; uint8_t v___x_473_; 
v___x_472_ = lean_array_get_size(v_source_470_);
v___x_473_ = lean_nat_dec_lt(v_i_469_, v___x_472_);
if (v___x_473_ == 0)
{
lean_dec_ref(v_source_470_);
lean_dec(v_i_469_);
return v_target_471_;
}
else
{
lean_object* v_xs_474_; lean_object* v_es_475_; lean_object* v___x_476_; lean_object* v_source_477_; lean_object* v_target_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v_xs_474_ = lean_ensure_exclusive_array(v_source_470_);
v_es_475_ = lean_array_fget_borrowed(v_xs_474_, v_i_469_);
v___x_476_ = lean_box(0);
v_source_477_ = lean_array_fset_exclusive_no_dec(v_xs_474_, v_i_469_, v___x_476_);
v_target_478_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6___redArg(v_target_471_, v_es_475_);
v___x_479_ = lean_unsigned_to_nat(1u);
v___x_480_ = lean_nat_add(v_i_469_, v___x_479_);
lean_dec(v_i_469_);
v_i_469_ = v___x_480_;
v_source_470_ = v_source_477_;
v_target_471_ = v_target_478_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3___redArg(lean_object* v_data_482_){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v_nbuckets_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_483_ = lean_array_get_size(v_data_482_);
v___x_484_ = lean_unsigned_to_nat(2u);
v_nbuckets_485_ = lean_nat_mul(v___x_483_, v___x_484_);
v___x_486_ = lean_unsigned_to_nat(0u);
v___x_487_ = lean_box(0);
v___x_488_ = lean_mk_array(v_nbuckets_485_, v___x_487_);
v___x_489_ = lean_array_propagate_mark(v_data_482_, v___x_488_);
v___x_490_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4___redArg(v___x_486_, v_data_482_, v___x_489_);
return v___x_490_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg(lean_object* v_a_491_, lean_object* v_x_492_){
_start:
{
if (!lean_is_scalar(v_x_492_))
{
lean_object* v_key_494_; lean_object* v_tail_495_; size_t v___x_496_; size_t v___x_497_; uint8_t v___x_498_; 
v_key_494_ = lean_ctor_get(v_x_492_, 0);
v_tail_495_ = lean_ctor_get(v_x_492_, 2);
v___x_496_ = lean_ptr_addr(v_key_494_);
v___x_497_ = lean_ptr_addr(v_a_491_);
v___x_498_ = lean_usize_dec_eq(v___x_496_, v___x_497_);
if (v___x_498_ == 0)
{
v_x_492_ = v_tail_495_;
goto _start;
}
else
{
return v___x_498_;
}
}
else
{
uint8_t v___x_493_; 
v___x_493_ = 0;
return v___x_493_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg___boxed(lean_object* v_a_500_, lean_object* v_x_501_){
_start:
{
uint8_t v_res_502_; lean_object* v_r_503_; 
v_res_502_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg(v_a_500_, v_x_501_);
lean_dec(v_x_501_);
lean_dec_ref(v_a_500_);
v_r_503_ = lean_box(v_res_502_);
return v_r_503_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(lean_object* v_m_504_, lean_object* v_a_505_, lean_object* v_b_506_){
_start:
{
lean_object* v_size_507_; lean_object* v_buckets_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_554_; 
v_size_507_ = lean_ctor_get(v_m_504_, 0);
v_buckets_508_ = lean_ctor_get(v_m_504_, 1);
v_isSharedCheck_554_ = !lean_is_exclusive(v_m_504_);
if (v_isSharedCheck_554_ == 0)
{
v___x_510_ = v_m_504_;
v_isShared_511_ = v_isSharedCheck_554_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_buckets_508_);
lean_inc(v_size_507_);
lean_dec(v_m_504_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_554_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; size_t v___x_513_; size_t v___x_514_; size_t v___x_515_; uint64_t v___x_516_; uint64_t v___x_517_; uint64_t v___x_518_; uint64_t v_fold_519_; uint64_t v___x_520_; uint64_t v___x_521_; uint64_t v___x_522_; size_t v___x_523_; size_t v___x_524_; size_t v___x_525_; size_t v___x_526_; size_t v___x_527_; lean_object* v_bkt_528_; uint8_t v___x_529_; 
v___x_512_ = lean_array_get_size(v_buckets_508_);
v___x_513_ = lean_ptr_addr(v_a_505_);
v___x_514_ = ((size_t)3ULL);
v___x_515_ = lean_usize_shift_right(v___x_513_, v___x_514_);
v___x_516_ = lean_usize_to_uint64(v___x_515_);
v___x_517_ = 32ULL;
v___x_518_ = lean_uint64_shift_right(v___x_516_, v___x_517_);
v_fold_519_ = lean_uint64_xor(v___x_516_, v___x_518_);
v___x_520_ = 16ULL;
v___x_521_ = lean_uint64_shift_right(v_fold_519_, v___x_520_);
v___x_522_ = lean_uint64_xor(v_fold_519_, v___x_521_);
v___x_523_ = lean_uint64_to_usize(v___x_522_);
v___x_524_ = lean_usize_of_nat(v___x_512_);
v___x_525_ = ((size_t)1ULL);
v___x_526_ = lean_usize_sub(v___x_524_, v___x_525_);
v___x_527_ = lean_usize_land(v___x_523_, v___x_526_);
v_bkt_528_ = lean_array_uget_borrowed(v_buckets_508_, v___x_527_);
v___x_529_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg(v_a_505_, v_bkt_528_);
if (v___x_529_ == 0)
{
lean_object* v___x_530_; lean_object* v_size_x27_531_; lean_object* v___x_532_; lean_object* v_buckets_x27_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_530_ = lean_unsigned_to_nat(1u);
v_size_x27_531_ = lean_nat_add(v_size_507_, v___x_530_);
lean_dec(v_size_507_);
lean_inc(v_bkt_528_);
v___x_532_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_532_, 0, v_a_505_);
lean_ctor_set(v___x_532_, 1, v_b_506_);
lean_ctor_set(v___x_532_, 2, v_bkt_528_);
v_buckets_x27_533_ = lean_array_uset(v_buckets_508_, v___x_527_, v___x_532_);
v___x_534_ = lean_unsigned_to_nat(4u);
v___x_535_ = lean_nat_mul(v_size_x27_531_, v___x_534_);
v___x_536_ = lean_unsigned_to_nat(3u);
v___x_537_ = lean_nat_div(v___x_535_, v___x_536_);
lean_dec(v___x_535_);
v___x_538_ = lean_array_get_size(v_buckets_x27_533_);
v___x_539_ = lean_nat_dec_le(v___x_537_, v___x_538_);
lean_dec(v___x_537_);
if (v___x_539_ == 0)
{
lean_object* v_val_540_; lean_object* v___x_542_; 
v_val_540_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3___redArg(v_buckets_x27_533_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 1, v_val_540_);
lean_ctor_set(v___x_510_, 0, v_size_x27_531_);
v___x_542_ = v___x_510_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v_size_x27_531_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v_val_540_);
v___x_542_ = v_reuseFailAlloc_543_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
return v___x_542_;
}
}
else
{
lean_object* v___x_545_; 
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 1, v_buckets_x27_533_);
lean_ctor_set(v___x_510_, 0, v_size_x27_531_);
v___x_545_ = v___x_510_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_size_x27_531_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v_buckets_x27_533_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
return v___x_545_;
}
}
}
else
{
lean_object* v___x_547_; lean_object* v_buckets_x27_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_552_; 
lean_inc(v_bkt_528_);
v___x_547_ = lean_box(0);
v_buckets_x27_548_ = lean_array_uset(v_buckets_508_, v___x_527_, v___x_547_);
v___x_549_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4___redArg(v_a_505_, v_b_506_, v_bkt_528_);
v___x_550_ = lean_array_uset(v_buckets_x27_548_, v___x_527_, v___x_549_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 1, v___x_550_);
v___x_552_ = v___x_510_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v_size_507_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v___x_550_);
v___x_552_ = v_reuseFailAlloc_553_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
return v___x_552_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(lean_object* v_e_555_, lean_object* v_r_556_, lean_object* v_a_557_){
_start:
{
lean_object* v_map_558_; lean_object* v_set_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_583_; 
v_map_558_ = lean_ctor_get(v_a_557_, 0);
v_set_559_ = lean_ctor_get(v_a_557_, 1);
v_isSharedCheck_583_ = !lean_is_exclusive(v_a_557_);
if (v_isSharedCheck_583_ == 0)
{
v___x_561_ = v_a_557_;
v_isShared_562_ = v_isSharedCheck_583_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_set_559_);
lean_inc(v_map_558_);
lean_dec(v_a_557_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_583_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_563_; uint64_t v___x_564_; size_t v___x_565_; lean_object* v___x_566_; size_t v___x_567_; size_t v___x_568_; uint8_t v___x_569_; 
v___x_563_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_564_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_r_556_);
v___x_565_ = lean_uint64_to_usize(v___x_564_);
v___x_566_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_559_, v___x_565_, v_r_556_, v___x_563_);
v___x_567_ = lean_ptr_addr(v___x_566_);
v___x_568_ = lean_ptr_addr(v___x_563_);
v___x_569_ = lean_usize_dec_eq(v___x_567_, v___x_568_);
if (v___x_569_ == 0)
{
lean_object* v___x_570_; lean_object* v___x_572_; 
lean_dec_ref(v_r_556_);
lean_inc_ref(v___x_566_);
v___x_570_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(v_map_558_, v_e_555_, v___x_566_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 0, v___x_570_);
v___x_572_ = v___x_561_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v___x_570_);
lean_ctor_set(v_reuseFailAlloc_574_, 1, v_set_559_);
v___x_572_ = v_reuseFailAlloc_574_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
lean_object* v___x_573_; 
v___x_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_573_, 0, v___x_566_);
lean_ctor_set(v___x_573_, 1, v___x_572_);
return v___x_573_;
}
}
else
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_580_; 
lean_dec_ref(v___x_566_);
lean_inc_ref_n(v_r_556_, 4);
v___x_575_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(v_map_558_, v_e_555_, v_r_556_);
v___x_576_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(v___x_575_, v_r_556_, v_r_556_);
v___x_577_ = lean_box(0);
v___x_578_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_set_559_, v_r_556_, v___x_577_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 1, v___x_578_);
lean_ctor_set(v___x_561_, 0, v___x_576_);
v___x_580_ = v___x_561_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_576_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v___x_578_);
v___x_580_ = v_reuseFailAlloc_582_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
lean_object* v___x_581_; 
v___x_581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_581_, 0, v_r_556_);
lean_ctor_set(v___x_581_, 1, v___x_580_);
return v___x_581_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save(lean_object* v_e_584_, lean_object* v_r_585_, lean_object* v_a_586_, lean_object* v_a_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_584_, v_r_585_, v_a_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___boxed(lean_object* v_e_589_, lean_object* v_r_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save(v_e_589_, v_r_590_, v_a_591_, v_a_592_);
lean_dec_ref(v_a_591_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0(lean_object* v_00_u03b2_594_, lean_object* v_x_595_, size_t v_x_596_, lean_object* v_x_597_, lean_object* v_x_598_){
_start:
{
lean_object* v___x_599_; 
v___x_599_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_x_595_, v_x_596_, v_x_597_, v_x_598_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___boxed(lean_object* v_00_u03b2_600_, lean_object* v_x_601_, lean_object* v_x_602_, lean_object* v_x_603_, lean_object* v_x_604_){
_start:
{
size_t v_x_2047__boxed_605_; lean_object* v_res_606_; 
v_x_2047__boxed_605_ = lean_unbox_usize(v_x_602_);
lean_dec(v_x_602_);
v_res_606_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0(v_00_u03b2_600_, v_x_601_, v_x_2047__boxed_605_, v_x_603_, v_x_604_);
lean_dec_ref(v_x_604_);
lean_dec_ref(v_x_603_);
lean_dec_ref(v_x_601_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1(lean_object* v_00_u03b2_607_, lean_object* v_m_608_, lean_object* v_a_609_, lean_object* v_b_610_){
_start:
{
lean_object* v___x_611_; 
v___x_611_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(v_m_608_, v_a_609_, v_b_610_);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2(lean_object* v_00_u03b2_612_, lean_object* v_x_613_, lean_object* v_x_614_, lean_object* v_x_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_x_613_, v_x_614_, v_x_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0(lean_object* v_00_u03b2_617_, lean_object* v_keys_618_, lean_object* v_vals_619_, lean_object* v_heq_620_, lean_object* v_i_621_, lean_object* v_k_622_, lean_object* v_k_u2080_623_){
_start:
{
lean_object* v___x_624_; 
v___x_624_ = l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_keys_618_, v_i_621_, v_k_622_, v_k_u2080_623_);
return v___x_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___boxed(lean_object* v_00_u03b2_625_, lean_object* v_keys_626_, lean_object* v_vals_627_, lean_object* v_heq_628_, lean_object* v_i_629_, lean_object* v_k_630_, lean_object* v_k_u2080_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Lean_PersistentHashMap_findKeyDAtAux___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0(v_00_u03b2_625_, v_keys_626_, v_vals_627_, v_heq_628_, v_i_629_, v_k_630_, v_k_u2080_631_);
lean_dec_ref(v_k_u2080_631_);
lean_dec_ref(v_k_630_);
lean_dec_ref(v_vals_627_);
lean_dec_ref(v_keys_626_);
return v_res_632_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2(lean_object* v_00_u03b2_633_, lean_object* v_a_634_, lean_object* v_x_635_){
_start:
{
uint8_t v___x_636_; 
v___x_636_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg(v_a_634_, v_x_635_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___boxed(lean_object* v_00_u03b2_637_, lean_object* v_a_638_, lean_object* v_x_639_){
_start:
{
uint8_t v_res_640_; lean_object* v_r_641_; 
v_res_640_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2(v_00_u03b2_637_, v_a_638_, v_x_639_);
lean_dec(v_x_639_);
lean_dec_ref(v_a_638_);
v_r_641_ = lean_box(v_res_640_);
return v_r_641_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3(lean_object* v_00_u03b2_642_, lean_object* v_data_643_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3___redArg(v_data_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4(lean_object* v_00_u03b2_645_, lean_object* v_a_646_, lean_object* v_b_647_, lean_object* v_x_648_){
_start:
{
lean_object* v___x_649_; 
v___x_649_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4___redArg(v_a_646_, v_b_647_, v_x_648_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6(lean_object* v_00_u03b2_650_, lean_object* v_x_651_, size_t v_x_652_, size_t v_x_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_x_651_, v_x_652_, v_x_653_, v_x_654_, v_x_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___boxed(lean_object* v_00_u03b2_657_, lean_object* v_x_658_, lean_object* v_x_659_, lean_object* v_x_660_, lean_object* v_x_661_, lean_object* v_x_662_){
_start:
{
size_t v_x_2084__boxed_663_; size_t v_x_2085__boxed_664_; lean_object* v_res_665_; 
v_x_2084__boxed_663_ = lean_unbox_usize(v_x_659_);
lean_dec(v_x_659_);
v_x_2085__boxed_664_ = lean_unbox_usize(v_x_660_);
lean_dec(v_x_660_);
v_res_665_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6(v_00_u03b2_657_, v_x_658_, v_x_2084__boxed_663_, v_x_2085__boxed_664_, v_x_661_, v_x_662_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_666_, lean_object* v_i_667_, lean_object* v_source_668_, lean_object* v_target_669_){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4___redArg(v_i_667_, v_source_668_, v_target_669_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8(lean_object* v_00_u03b2_671_, lean_object* v_n_672_, lean_object* v_k_673_, lean_object* v_v_674_){
_start:
{
lean_object* v___x_675_; 
v___x_675_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8___redArg(v_n_672_, v_k_673_, v_v_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9(lean_object* v_00_u03b2_676_, size_t v_depth_677_, lean_object* v_keys_678_, lean_object* v_vals_679_, lean_object* v_heq_680_, lean_object* v_i_681_, lean_object* v_entries_682_){
_start:
{
lean_object* v___x_683_; 
v___x_683_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg(v_depth_677_, v_keys_678_, v_vals_679_, v_i_681_, v_entries_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___boxed(lean_object* v_00_u03b2_684_, lean_object* v_depth_685_, lean_object* v_keys_686_, lean_object* v_vals_687_, lean_object* v_heq_688_, lean_object* v_i_689_, lean_object* v_entries_690_){
_start:
{
size_t v_depth_boxed_691_; lean_object* v_res_692_; 
v_depth_boxed_691_ = lean_unbox_usize(v_depth_685_);
lean_dec(v_depth_685_);
v_res_692_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9(v_00_u03b2_684_, v_depth_boxed_691_, v_keys_686_, v_vals_687_, v_heq_688_, v_i_689_, v_entries_690_);
lean_dec_ref(v_vals_687_);
lean_dec_ref(v_keys_686_);
return v_res_692_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_693_, lean_object* v_x_694_, lean_object* v_x_695_){
_start:
{
lean_object* v___x_696_; 
v___x_696_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6___redArg(v_x_694_, v_x_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_697_, lean_object* v_x_698_, lean_object* v_x_699_, lean_object* v_x_700_, lean_object* v_x_701_){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10___redArg(v_x_698_, v_x_699_, v_x_700_, v_x_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit(lean_object* v_e_705_, lean_object* v_k_706_, lean_object* v_a_707_, lean_object* v_a_708_){
_start:
{
lean_object* v_map_709_; lean_object* v_set_710_; lean_object* v___f_711_; lean_object* v___f_712_; lean_object* v___x_713_; 
v_map_709_ = lean_ctor_get(v_a_708_, 0);
v_set_710_ = lean_ctor_get(v_a_708_, 1);
v___f_711_ = ((lean_object*)(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__0));
v___f_712_ = ((lean_object*)(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__1));
lean_inc_ref(v_e_705_);
v___x_713_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_711_, v___f_712_, v_map_709_, v_e_705_);
if (lean_obj_tag(v___x_713_) == 1)
{
lean_object* v_val_714_; lean_object* v___x_715_; 
lean_dec_ref(v_k_706_);
lean_dec_ref(v_e_705_);
v_val_714_ = lean_ctor_get(v___x_713_, 0);
lean_inc(v_val_714_);
lean_dec_ref_known(v___x_713_, 1);
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v_val_714_);
lean_ctor_set(v___x_715_, 1, v_a_708_);
return v___x_715_;
}
else
{
lean_object* v___f_716_; lean_object* v___x_717_; uint64_t v___x_718_; size_t v___x_719_; lean_object* v___x_720_; size_t v___x_721_; size_t v___x_722_; uint8_t v___x_723_; 
lean_dec(v___x_713_);
v___f_716_ = ((lean_object*)(l_Lean_Meta_Sym_instBEqAlphaKey___closed__0));
v___x_717_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_718_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_705_);
v___x_719_ = lean_uint64_to_usize(v___x_718_);
lean_inc_ref(v_e_705_);
lean_inc_ref(v_set_710_);
v___x_720_ = l_Lean_PersistentHashMap_findKeyDAux___redArg(v___f_716_, v_set_710_, v___x_719_, v_e_705_, v___x_717_);
v___x_721_ = lean_ptr_addr(v___x_720_);
v___x_722_ = lean_ptr_addr(v___x_717_);
v___x_723_ = lean_usize_dec_eq(v___x_721_, v___x_722_);
if (v___x_723_ == 0)
{
lean_object* v___x_724_; 
lean_dec_ref(v_k_706_);
lean_dec_ref(v_e_705_);
v___x_724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_720_);
lean_ctor_set(v___x_724_, 1, v_a_708_);
return v___x_724_;
}
else
{
lean_object* v___x_725_; 
lean_dec(v___x_720_);
lean_inc_ref(v_a_707_);
v___x_725_ = lean_apply_2(v_k_706_, v_a_707_, v_a_708_);
if (lean_ptr_tag(v___x_725_) == 0)
{
lean_object* v_a_726_; lean_object* v_a_727_; lean_object* v___x_728_; 
v_a_726_ = lean_ctor_get(v___x_725_, 0);
lean_inc(v_a_726_);
v_a_727_ = lean_ctor_get(v___x_725_, 1);
lean_inc(v_a_727_);
lean_dec_ref_known(v___x_725_, 2);
v___x_728_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_705_, v_a_726_, v_a_727_);
return v___x_728_;
}
else
{
lean_dec_ref(v_e_705_);
return v___x_725_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___boxed(lean_object* v_e_729_, lean_object* v_k_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit(v_e_729_, v_k_730_, v_a_731_, v_a_732_);
lean_dec_ref(v_a_731_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg(lean_object* v_a_734_, lean_object* v_x_735_){
_start:
{
if (!lean_is_scalar(v_x_735_))
{
lean_object* v_key_737_; lean_object* v_value_738_; lean_object* v_tail_739_; size_t v___x_740_; size_t v___x_741_; uint8_t v___x_742_; 
v_key_737_ = lean_ctor_get(v_x_735_, 0);
v_value_738_ = lean_ctor_get(v_x_735_, 1);
v_tail_739_ = lean_ctor_get(v_x_735_, 2);
v___x_740_ = lean_ptr_addr(v_key_737_);
v___x_741_ = lean_ptr_addr(v_a_734_);
v___x_742_ = lean_usize_dec_eq(v___x_740_, v___x_741_);
if (v___x_742_ == 0)
{
v_x_735_ = v_tail_739_;
goto _start;
}
else
{
lean_object* v___x_744_; 
lean_inc(v_value_738_);
v___x_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_744_, 0, v_value_738_);
return v___x_744_;
}
}
else
{
lean_object* v___x_736_; 
v___x_736_ = lean_box(0);
return v___x_736_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg___boxed(lean_object* v_a_745_, lean_object* v_x_746_){
_start:
{
lean_object* v_res_747_; 
v_res_747_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg(v_a_745_, v_x_746_);
lean_dec(v_x_746_);
lean_dec_ref(v_a_745_);
return v_res_747_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(lean_object* v_m_748_, lean_object* v_a_749_){
_start:
{
lean_object* v_buckets_750_; lean_object* v___x_751_; size_t v___x_752_; size_t v___x_753_; size_t v___x_754_; uint64_t v___x_755_; uint64_t v___x_756_; uint64_t v___x_757_; uint64_t v_fold_758_; uint64_t v___x_759_; uint64_t v___x_760_; uint64_t v___x_761_; size_t v___x_762_; size_t v___x_763_; size_t v___x_764_; size_t v___x_765_; size_t v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
v_buckets_750_ = lean_ctor_get(v_m_748_, 1);
v___x_751_ = lean_array_get_size(v_buckets_750_);
v___x_752_ = lean_ptr_addr(v_a_749_);
v___x_753_ = ((size_t)3ULL);
v___x_754_ = lean_usize_shift_right(v___x_752_, v___x_753_);
v___x_755_ = lean_usize_to_uint64(v___x_754_);
v___x_756_ = 32ULL;
v___x_757_ = lean_uint64_shift_right(v___x_755_, v___x_756_);
v_fold_758_ = lean_uint64_xor(v___x_755_, v___x_757_);
v___x_759_ = 16ULL;
v___x_760_ = lean_uint64_shift_right(v_fold_758_, v___x_759_);
v___x_761_ = lean_uint64_xor(v_fold_758_, v___x_760_);
v___x_762_ = lean_uint64_to_usize(v___x_761_);
v___x_763_ = lean_usize_of_nat(v___x_751_);
v___x_764_ = ((size_t)1ULL);
v___x_765_ = lean_usize_sub(v___x_763_, v___x_764_);
v___x_766_ = lean_usize_land(v___x_762_, v___x_765_);
v___x_767_ = lean_array_uget_borrowed(v_buckets_750_, v___x_766_);
v___x_768_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg(v_a_749_, v___x_767_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg___boxed(lean_object* v_m_769_, lean_object* v_a_770_){
_start:
{
lean_object* v_res_771_; 
v_res_771_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_m_769_, v_a_770_);
lean_dec_ref(v_a_770_);
lean_dec_ref(v_m_769_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_772_, lean_object* v_vals_773_, lean_object* v_i_774_, lean_object* v_k_775_){
_start:
{
lean_object* v___x_776_; uint8_t v___x_777_; 
v___x_776_ = lean_array_get_size(v_keys_772_);
v___x_777_ = lean_nat_dec_lt(v_i_774_, v___x_776_);
if (v___x_777_ == 0)
{
lean_object* v___x_778_; 
lean_dec(v_i_774_);
v___x_778_ = lean_box(0);
return v___x_778_;
}
else
{
lean_object* v_k_x27_779_; uint8_t v___x_780_; 
v_k_x27_779_ = lean_array_fget_borrowed(v_keys_772_, v_i_774_);
v___x_780_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_775_, v_k_x27_779_);
if (v___x_780_ == 0)
{
lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_781_ = lean_unsigned_to_nat(1u);
v___x_782_ = lean_nat_add(v_i_774_, v___x_781_);
lean_dec(v_i_774_);
v_i_774_ = v___x_782_;
goto _start;
}
else
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; 
v___x_784_ = lean_array_fget_borrowed(v_vals_773_, v_i_774_);
lean_dec(v_i_774_);
lean_inc(v___x_784_);
lean_inc(v_k_x27_779_);
v___x_785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_785_, 0, v_k_x27_779_);
lean_ctor_set(v___x_785_, 1, v___x_784_);
v___x_786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_786_, 0, v___x_785_);
return v___x_786_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_787_, lean_object* v_vals_788_, lean_object* v_i_789_, lean_object* v_k_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(v_keys_787_, v_vals_788_, v_i_789_, v_k_790_);
lean_dec_ref(v_k_790_);
lean_dec_ref(v_vals_788_);
lean_dec_ref(v_keys_787_);
return v_res_791_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg(lean_object* v_x_792_, size_t v_x_793_, lean_object* v_x_794_){
_start:
{
if (lean_ptr_tag(v_x_792_) == 0)
{
lean_object* v_es_795_; lean_object* v___x_796_; size_t v___x_797_; size_t v___x_798_; lean_object* v_j_799_; lean_object* v___x_800_; 
v_es_795_ = lean_ctor_get(v_x_792_, 0);
v___x_796_ = lean_box(2);
v___x_797_ = ((size_t)31ULL);
v___x_798_ = lean_usize_land(v_x_793_, v___x_797_);
v_j_799_ = lean_usize_to_nat(v___x_798_);
v___x_800_ = lean_array_get_borrowed(v___x_796_, v_es_795_, v_j_799_);
lean_dec(v_j_799_);
switch(lean_obj_tag(v___x_800_))
{
case 0:
{
lean_object* v_key_801_; lean_object* v_val_802_; uint8_t v___x_803_; 
v_key_801_ = lean_ctor_get(v___x_800_, 0);
v_val_802_ = lean_ctor_get(v___x_800_, 1);
v___x_803_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_794_, v_key_801_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; 
v___x_804_ = lean_box(0);
return v___x_804_;
}
else
{
lean_object* v___x_805_; lean_object* v___x_806_; 
lean_inc(v_val_802_);
lean_inc(v_key_801_);
v___x_805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_805_, 0, v_key_801_);
lean_ctor_set(v___x_805_, 1, v_val_802_);
v___x_806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_806_, 0, v___x_805_);
return v___x_806_;
}
}
case 1:
{
lean_object* v_node_807_; size_t v___x_808_; size_t v___x_809_; 
v_node_807_ = lean_ctor_get(v___x_800_, 0);
v___x_808_ = ((size_t)5ULL);
v___x_809_ = lean_usize_shift_right(v_x_793_, v___x_808_);
v_x_792_ = v_node_807_;
v_x_793_ = v___x_809_;
goto _start;
}
default: 
{
lean_object* v___x_811_; 
v___x_811_ = lean_box(0);
return v___x_811_;
}
}
}
else
{
lean_object* v_ks_812_; lean_object* v_vs_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v_ks_812_ = lean_ctor_get(v_x_792_, 0);
v_vs_813_ = lean_ctor_get(v_x_792_, 1);
v___x_814_ = lean_unsigned_to_nat(0u);
v___x_815_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(v_ks_812_, v_vs_813_, v___x_814_, v_x_794_);
return v___x_815_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg___boxed(lean_object* v_x_816_, lean_object* v_x_817_, lean_object* v_x_818_){
_start:
{
size_t v_x_7133__boxed_819_; lean_object* v_res_820_; 
v_x_7133__boxed_819_ = lean_unbox_usize(v_x_817_);
lean_dec(v_x_817_);
v_res_820_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg(v_x_816_, v_x_7133__boxed_819_, v_x_818_);
lean_dec_ref(v_x_818_);
lean_dec_ref(v_x_816_);
return v_res_820_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(lean_object* v_x_821_, lean_object* v_x_822_){
_start:
{
uint64_t v___x_823_; size_t v___x_824_; lean_object* v___x_825_; 
v___x_823_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_x_822_);
v___x_824_ = lean_uint64_to_usize(v___x_823_);
v___x_825_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg(v_x_821_, v___x_824_, v_x_822_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg___boxed(lean_object* v_x_826_, lean_object* v_x_827_){
_start:
{
lean_object* v_res_828_; 
v_res_828_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(v_x_826_, v_x_827_);
lean_dec_ref(v_x_827_);
lean_dec_ref(v_x_826_);
return v_res_828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(lean_object* v_e_829_, lean_object* v_a_830_, lean_object* v_a_831_){
_start:
{
switch(lean_ptr_tag(v_e_829_))
{
case 4:
{
lean_object* v_declName_832_; lean_object* v_map_833_; lean_object* v_set_834_; lean_object* v___x_835_; 
v_declName_832_ = lean_ctor_get(v_e_829_, 0);
v_map_833_ = lean_ctor_get(v_a_831_, 0);
v_set_834_ = lean_ctor_get(v_a_831_, 1);
v___x_835_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(v_set_834_, v_e_829_);
if (!lean_is_scalar(v___x_835_))
{
lean_object* v_val_851_; lean_object* v_fst_852_; lean_object* v___x_854_; uint8_t v_isShared_855_; uint8_t v_isSharedCheck_859_; 
lean_dec_ref_known(v_e_829_, 2);
v_val_851_ = lean_ctor_get(v___x_835_, 0);
lean_inc(v_val_851_);
lean_dec_ref_known(v___x_835_, 1);
v_fst_852_ = lean_ctor_get(v_val_851_, 0);
v_isSharedCheck_859_ = !lean_is_exclusive(v_val_851_);
if (v_isSharedCheck_859_ == 0)
{
lean_object* v_unused_860_; 
v_unused_860_ = lean_ctor_get(v_val_851_, 1);
lean_dec(v_unused_860_);
v___x_854_ = v_val_851_;
v_isShared_855_ = v_isSharedCheck_859_;
goto v_resetjp_853_;
}
else
{
lean_inc(v_fst_852_);
lean_dec(v_val_851_);
v___x_854_ = lean_box(0);
v_isShared_855_ = v_isSharedCheck_859_;
goto v_resetjp_853_;
}
v_resetjp_853_:
{
lean_object* v___x_857_; 
if (v_isShared_855_ == 0)
{
lean_ctor_set(v___x_854_, 1, v_a_831_);
v___x_857_ = v___x_854_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v_fst_852_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v_a_831_);
v___x_857_ = v_reuseFailAlloc_858_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
return v___x_857_;
}
}
}
else
{
uint8_t v___x_836_; 
lean_inc(v_declName_832_);
v___x_836_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_isReducible(v_a_830_, v_declName_832_);
if (v___x_836_ == 0)
{
lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_846_; 
lean_inc_ref(v_set_834_);
lean_inc_ref(v_map_833_);
v_isSharedCheck_846_ = !lean_is_exclusive(v_a_831_);
if (v_isSharedCheck_846_ == 0)
{
lean_object* v_unused_847_; lean_object* v_unused_848_; 
v_unused_847_ = lean_ctor_get(v_a_831_, 1);
lean_dec(v_unused_847_);
v_unused_848_ = lean_ctor_get(v_a_831_, 0);
lean_dec(v_unused_848_);
v___x_838_ = v_a_831_;
v_isShared_839_ = v_isSharedCheck_846_;
goto v_resetjp_837_;
}
else
{
lean_dec(v_a_831_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_846_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_843_; 
v___x_840_ = lean_box(0);
lean_inc_ref(v_e_829_);
v___x_841_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_set_834_, v_e_829_, v___x_840_);
if (v_isShared_839_ == 0)
{
lean_ctor_set(v___x_838_, 1, v___x_841_);
v___x_843_ = v___x_838_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_map_833_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v___x_841_);
v___x_843_ = v_reuseFailAlloc_845_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
lean_object* v___x_844_; 
v___x_844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_844_, 0, v_e_829_);
lean_ctor_set(v___x_844_, 1, v___x_843_);
return v___x_844_;
}
}
}
else
{
lean_object* v___x_849_; lean_object* v___x_850_; 
lean_dec_ref_known(v_e_829_, 2);
v___x_849_ = lean_box(0);
v___x_850_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_849_);
lean_ctor_set(v___x_850_, 1, v_a_831_);
return v___x_850_;
}
}
}
case 5:
{
lean_object* v_fn_861_; lean_object* v_arg_862_; lean_object* v_map_863_; lean_object* v_set_864_; lean_object* v___x_865_; 
v_fn_861_ = lean_ctor_get(v_e_829_, 0);
v_arg_862_ = lean_ctor_get(v_e_829_, 1);
v_map_863_ = lean_ctor_get(v_a_831_, 0);
v_set_864_ = lean_ctor_get(v_a_831_, 1);
v___x_865_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_863_, v_e_829_);
if (lean_obj_tag(v___x_865_) == 1)
{
lean_object* v_val_866_; lean_object* v___x_867_; 
lean_dec_ref_known(v_e_829_, 2);
v_val_866_ = lean_ctor_get(v___x_865_, 0);
lean_inc(v_val_866_);
lean_dec_ref_known(v___x_865_, 1);
v___x_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_867_, 0, v_val_866_);
lean_ctor_set(v___x_867_, 1, v_a_831_);
return v___x_867_;
}
else
{
lean_object* v___x_868_; uint64_t v___x_869_; size_t v___x_870_; lean_object* v___x_871_; size_t v___x_872_; size_t v___x_873_; uint8_t v___x_874_; 
lean_dec(v___x_865_);
v___x_868_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_869_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_829_);
v___x_870_ = lean_uint64_to_usize(v___x_869_);
v___x_871_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_864_, v___x_870_, v_e_829_, v___x_868_);
v___x_872_ = lean_ptr_addr(v___x_871_);
v___x_873_ = lean_ptr_addr(v___x_868_);
v___x_874_ = lean_usize_dec_eq(v___x_872_, v___x_873_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; 
lean_dec_ref_known(v_e_829_, 2);
v___x_875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_875_, 0, v___x_871_);
lean_ctor_set(v___x_875_, 1, v_a_831_);
return v___x_875_;
}
else
{
lean_object* v___x_876_; 
lean_dec_ref(v___x_871_);
lean_inc_ref(v_fn_861_);
v___x_876_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_fn_861_, v_a_830_, v_a_831_);
if (lean_ptr_tag(v___x_876_) == 0)
{
lean_object* v_a_877_; lean_object* v_a_878_; lean_object* v___x_879_; 
v_a_877_ = lean_ctor_get(v___x_876_, 0);
lean_inc(v_a_877_);
v_a_878_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_a_878_);
lean_dec_ref_known(v___x_876_, 2);
lean_inc_ref(v_arg_862_);
v___x_879_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_arg_862_, v_a_830_, v_a_878_);
if (lean_ptr_tag(v___x_879_) == 0)
{
lean_object* v_a_880_; lean_object* v_a_881_; size_t v___x_882_; size_t v___x_883_; uint8_t v___x_884_; 
v_a_880_ = lean_ctor_get(v___x_879_, 0);
lean_inc(v_a_880_);
v_a_881_ = lean_ctor_get(v___x_879_, 1);
lean_inc(v_a_881_);
lean_dec_ref_known(v___x_879_, 2);
v___x_882_ = lean_ptr_addr(v_fn_861_);
v___x_883_ = lean_ptr_addr(v_a_877_);
v___x_884_ = lean_usize_dec_eq(v___x_882_, v___x_883_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_885_ = l_Lean_Expr_app___override(v_a_877_, v_a_880_);
v___x_886_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_885_, v_a_881_);
return v___x_886_;
}
else
{
size_t v___x_887_; size_t v___x_888_; uint8_t v___x_889_; 
v___x_887_ = lean_ptr_addr(v_arg_862_);
v___x_888_ = lean_ptr_addr(v_a_880_);
v___x_889_ = lean_usize_dec_eq(v___x_887_, v___x_888_);
if (v___x_889_ == 0)
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = l_Lean_Expr_app___override(v_a_877_, v_a_880_);
v___x_891_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_890_, v_a_881_);
return v___x_891_;
}
else
{
lean_object* v___x_892_; 
lean_dec(v_a_880_);
lean_dec(v_a_877_);
lean_inc_ref(v_e_829_);
v___x_892_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v_e_829_, v_a_881_);
return v___x_892_;
}
}
}
else
{
lean_dec(v_a_877_);
lean_dec_ref_known(v_e_829_, 2);
return v___x_879_;
}
}
else
{
lean_dec_ref_known(v_e_829_, 2);
return v___x_876_;
}
}
}
}
case 6:
{
lean_object* v_binderName_893_; lean_object* v_binderType_894_; lean_object* v_body_895_; uint8_t v_binderInfo_896_; lean_object* v_map_897_; lean_object* v_set_898_; lean_object* v___x_899_; 
v_binderName_893_ = lean_ctor_get(v_e_829_, 0);
v_binderType_894_ = lean_ctor_get(v_e_829_, 1);
v_body_895_ = lean_ctor_get(v_e_829_, 2);
v_binderInfo_896_ = lean_ctor_get_uint8(v_e_829_, sizeof(void*)*3 + 8);
v_map_897_ = lean_ctor_get(v_a_831_, 0);
v_set_898_ = lean_ctor_get(v_a_831_, 1);
v___x_899_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_897_, v_e_829_);
if (lean_obj_tag(v___x_899_) == 1)
{
lean_object* v_val_900_; lean_object* v___x_901_; 
lean_dec_ref_known(v_e_829_, 3);
v_val_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_val_900_);
lean_dec_ref_known(v___x_899_, 1);
v___x_901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_901_, 0, v_val_900_);
lean_ctor_set(v___x_901_, 1, v_a_831_);
return v___x_901_;
}
else
{
lean_object* v___x_902_; uint64_t v___x_903_; size_t v___x_904_; lean_object* v___x_905_; size_t v___x_906_; size_t v___x_907_; uint8_t v___x_908_; 
lean_dec(v___x_899_);
v___x_902_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_903_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_829_);
v___x_904_ = lean_uint64_to_usize(v___x_903_);
v___x_905_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_898_, v___x_904_, v_e_829_, v___x_902_);
v___x_906_ = lean_ptr_addr(v___x_905_);
v___x_907_ = lean_ptr_addr(v___x_902_);
v___x_908_ = lean_usize_dec_eq(v___x_906_, v___x_907_);
if (v___x_908_ == 0)
{
lean_object* v___x_909_; 
lean_dec_ref_known(v_e_829_, 3);
v___x_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_909_, 0, v___x_905_);
lean_ctor_set(v___x_909_, 1, v_a_831_);
return v___x_909_;
}
else
{
lean_object* v___x_910_; 
lean_dec_ref(v___x_905_);
lean_inc_ref(v_binderType_894_);
v___x_910_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_binderType_894_, v_a_830_, v_a_831_);
if (lean_ptr_tag(v___x_910_) == 0)
{
lean_object* v_a_911_; lean_object* v_a_912_; lean_object* v___x_913_; 
v_a_911_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_a_911_);
v_a_912_ = lean_ctor_get(v___x_910_, 1);
lean_inc(v_a_912_);
lean_dec_ref_known(v___x_910_, 2);
lean_inc_ref(v_body_895_);
v___x_913_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_body_895_, v_a_830_, v_a_912_);
if (lean_ptr_tag(v___x_913_) == 0)
{
lean_object* v_a_914_; lean_object* v_a_915_; size_t v___x_916_; size_t v___x_917_; uint8_t v___x_918_; 
v_a_914_ = lean_ctor_get(v___x_913_, 0);
lean_inc(v_a_914_);
v_a_915_ = lean_ctor_get(v___x_913_, 1);
lean_inc(v_a_915_);
lean_dec_ref_known(v___x_913_, 2);
v___x_916_ = lean_ptr_addr(v_binderType_894_);
v___x_917_ = lean_ptr_addr(v_a_911_);
v___x_918_ = lean_usize_dec_eq(v___x_916_, v___x_917_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; lean_object* v___x_920_; 
lean_inc(v_binderName_893_);
v___x_919_ = l_Lean_Expr_lam___override(v_binderName_893_, v_a_911_, v_a_914_, v_binderInfo_896_);
v___x_920_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_919_, v_a_915_);
return v___x_920_;
}
else
{
size_t v___x_921_; size_t v___x_922_; uint8_t v___x_923_; 
v___x_921_ = lean_ptr_addr(v_body_895_);
v___x_922_ = lean_ptr_addr(v_a_914_);
v___x_923_ = lean_usize_dec_eq(v___x_921_, v___x_922_);
if (v___x_923_ == 0)
{
lean_object* v___x_924_; lean_object* v___x_925_; 
lean_inc(v_binderName_893_);
v___x_924_ = l_Lean_Expr_lam___override(v_binderName_893_, v_a_911_, v_a_914_, v_binderInfo_896_);
v___x_925_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_924_, v_a_915_);
return v___x_925_;
}
else
{
uint8_t v___x_926_; 
v___x_926_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_896_, v_binderInfo_896_);
if (v___x_926_ == 0)
{
lean_object* v___x_927_; lean_object* v___x_928_; 
lean_inc(v_binderName_893_);
v___x_927_ = l_Lean_Expr_lam___override(v_binderName_893_, v_a_911_, v_a_914_, v_binderInfo_896_);
v___x_928_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_927_, v_a_915_);
return v___x_928_;
}
else
{
lean_object* v___x_929_; 
lean_dec(v_a_914_);
lean_dec(v_a_911_);
lean_inc_ref(v_e_829_);
v___x_929_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v_e_829_, v_a_915_);
return v___x_929_;
}
}
}
}
else
{
lean_dec(v_a_911_);
lean_dec_ref_known(v_e_829_, 3);
return v___x_913_;
}
}
else
{
lean_dec_ref_known(v_e_829_, 3);
return v___x_910_;
}
}
}
}
case 7:
{
lean_object* v_binderName_930_; lean_object* v_binderType_931_; lean_object* v_body_932_; uint8_t v_binderInfo_933_; lean_object* v_map_934_; lean_object* v_set_935_; lean_object* v___x_936_; 
v_binderName_930_ = lean_ctor_get(v_e_829_, 0);
v_binderType_931_ = lean_ctor_get(v_e_829_, 1);
v_body_932_ = lean_ctor_get(v_e_829_, 2);
v_binderInfo_933_ = lean_ctor_get_uint8(v_e_829_, sizeof(void*)*3 + 8);
v_map_934_ = lean_ctor_get(v_a_831_, 0);
v_set_935_ = lean_ctor_get(v_a_831_, 1);
v___x_936_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_934_, v_e_829_);
if (lean_obj_tag(v___x_936_) == 1)
{
lean_object* v_val_937_; lean_object* v___x_938_; 
lean_dec_ref_known(v_e_829_, 3);
v_val_937_ = lean_ctor_get(v___x_936_, 0);
lean_inc(v_val_937_);
lean_dec_ref_known(v___x_936_, 1);
v___x_938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_938_, 0, v_val_937_);
lean_ctor_set(v___x_938_, 1, v_a_831_);
return v___x_938_;
}
else
{
lean_object* v___x_939_; uint64_t v___x_940_; size_t v___x_941_; lean_object* v___x_942_; size_t v___x_943_; size_t v___x_944_; uint8_t v___x_945_; 
lean_dec(v___x_936_);
v___x_939_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_940_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_829_);
v___x_941_ = lean_uint64_to_usize(v___x_940_);
v___x_942_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_935_, v___x_941_, v_e_829_, v___x_939_);
v___x_943_ = lean_ptr_addr(v___x_942_);
v___x_944_ = lean_ptr_addr(v___x_939_);
v___x_945_ = lean_usize_dec_eq(v___x_943_, v___x_944_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; 
lean_dec_ref_known(v_e_829_, 3);
v___x_946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_946_, 0, v___x_942_);
lean_ctor_set(v___x_946_, 1, v_a_831_);
return v___x_946_;
}
else
{
lean_object* v___x_947_; 
lean_dec_ref(v___x_942_);
lean_inc_ref(v_binderType_931_);
v___x_947_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_binderType_931_, v_a_830_, v_a_831_);
if (lean_ptr_tag(v___x_947_) == 0)
{
lean_object* v_a_948_; lean_object* v_a_949_; lean_object* v___x_950_; 
v_a_948_ = lean_ctor_get(v___x_947_, 0);
lean_inc(v_a_948_);
v_a_949_ = lean_ctor_get(v___x_947_, 1);
lean_inc(v_a_949_);
lean_dec_ref_known(v___x_947_, 2);
lean_inc_ref(v_body_932_);
v___x_950_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_body_932_, v_a_830_, v_a_949_);
if (lean_ptr_tag(v___x_950_) == 0)
{
lean_object* v_a_951_; lean_object* v_a_952_; size_t v___x_953_; size_t v___x_954_; uint8_t v___x_955_; 
v_a_951_ = lean_ctor_get(v___x_950_, 0);
lean_inc(v_a_951_);
v_a_952_ = lean_ctor_get(v___x_950_, 1);
lean_inc(v_a_952_);
lean_dec_ref_known(v___x_950_, 2);
v___x_953_ = lean_ptr_addr(v_binderType_931_);
v___x_954_ = lean_ptr_addr(v_a_948_);
v___x_955_ = lean_usize_dec_eq(v___x_953_, v___x_954_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; lean_object* v___x_957_; 
lean_inc(v_binderName_930_);
v___x_956_ = l_Lean_Expr_forallE___override(v_binderName_930_, v_a_948_, v_a_951_, v_binderInfo_933_);
v___x_957_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_956_, v_a_952_);
return v___x_957_;
}
else
{
size_t v___x_958_; size_t v___x_959_; uint8_t v___x_960_; 
v___x_958_ = lean_ptr_addr(v_body_932_);
v___x_959_ = lean_ptr_addr(v_a_951_);
v___x_960_ = lean_usize_dec_eq(v___x_958_, v___x_959_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; lean_object* v___x_962_; 
lean_inc(v_binderName_930_);
v___x_961_ = l_Lean_Expr_forallE___override(v_binderName_930_, v_a_948_, v_a_951_, v_binderInfo_933_);
v___x_962_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_961_, v_a_952_);
return v___x_962_;
}
else
{
uint8_t v___x_963_; 
v___x_963_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_933_, v_binderInfo_933_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; lean_object* v___x_965_; 
lean_inc(v_binderName_930_);
v___x_964_ = l_Lean_Expr_forallE___override(v_binderName_930_, v_a_948_, v_a_951_, v_binderInfo_933_);
v___x_965_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_964_, v_a_952_);
return v___x_965_;
}
else
{
lean_object* v___x_966_; 
lean_dec(v_a_951_);
lean_dec(v_a_948_);
lean_inc_ref(v_e_829_);
v___x_966_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v_e_829_, v_a_952_);
return v___x_966_;
}
}
}
}
else
{
lean_dec(v_a_948_);
lean_dec_ref_known(v_e_829_, 3);
return v___x_950_;
}
}
else
{
lean_dec_ref_known(v_e_829_, 3);
return v___x_947_;
}
}
}
}
case 8:
{
lean_object* v_declName_967_; lean_object* v_type_968_; lean_object* v_value_969_; lean_object* v_body_970_; uint8_t v_nondep_971_; lean_object* v_map_972_; lean_object* v_set_973_; lean_object* v___x_974_; 
v_declName_967_ = lean_ctor_get(v_e_829_, 0);
v_type_968_ = lean_ctor_get(v_e_829_, 1);
v_value_969_ = lean_ctor_get(v_e_829_, 2);
v_body_970_ = lean_ctor_get(v_e_829_, 3);
v_nondep_971_ = lean_ctor_get_uint8(v_e_829_, sizeof(void*)*4 + 8);
v_map_972_ = lean_ctor_get(v_a_831_, 0);
v_set_973_ = lean_ctor_get(v_a_831_, 1);
v___x_974_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_972_, v_e_829_);
if (lean_obj_tag(v___x_974_) == 1)
{
lean_object* v_val_975_; lean_object* v___x_976_; 
lean_dec_ref_known(v_e_829_, 4);
v_val_975_ = lean_ctor_get(v___x_974_, 0);
lean_inc(v_val_975_);
lean_dec_ref_known(v___x_974_, 1);
v___x_976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_976_, 0, v_val_975_);
lean_ctor_set(v___x_976_, 1, v_a_831_);
return v___x_976_;
}
else
{
lean_object* v___x_977_; uint64_t v___x_978_; size_t v___x_979_; lean_object* v___x_980_; size_t v___x_981_; size_t v___x_982_; uint8_t v___x_983_; 
lean_dec(v___x_974_);
v___x_977_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_978_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_829_);
v___x_979_ = lean_uint64_to_usize(v___x_978_);
v___x_980_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_973_, v___x_979_, v_e_829_, v___x_977_);
v___x_981_ = lean_ptr_addr(v___x_980_);
v___x_982_ = lean_ptr_addr(v___x_977_);
v___x_983_ = lean_usize_dec_eq(v___x_981_, v___x_982_);
if (v___x_983_ == 0)
{
lean_object* v___x_984_; 
lean_dec_ref_known(v_e_829_, 4);
v___x_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_984_, 0, v___x_980_);
lean_ctor_set(v___x_984_, 1, v_a_831_);
return v___x_984_;
}
else
{
lean_object* v___x_985_; 
lean_dec_ref(v___x_980_);
lean_inc_ref(v_type_968_);
v___x_985_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_type_968_, v_a_830_, v_a_831_);
if (lean_ptr_tag(v___x_985_) == 0)
{
lean_object* v_a_986_; lean_object* v_a_987_; lean_object* v___x_988_; 
v_a_986_ = lean_ctor_get(v___x_985_, 0);
lean_inc(v_a_986_);
v_a_987_ = lean_ctor_get(v___x_985_, 1);
lean_inc(v_a_987_);
lean_dec_ref_known(v___x_985_, 2);
lean_inc_ref(v_value_969_);
v___x_988_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_value_969_, v_a_830_, v_a_987_);
if (lean_ptr_tag(v___x_988_) == 0)
{
lean_object* v_a_989_; lean_object* v_a_990_; lean_object* v___x_991_; 
v_a_989_ = lean_ctor_get(v___x_988_, 0);
lean_inc(v_a_989_);
v_a_990_ = lean_ctor_get(v___x_988_, 1);
lean_inc(v_a_990_);
lean_dec_ref_known(v___x_988_, 2);
lean_inc_ref(v_body_970_);
v___x_991_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_body_970_, v_a_830_, v_a_990_);
if (lean_ptr_tag(v___x_991_) == 0)
{
lean_object* v_a_992_; lean_object* v_a_993_; size_t v___x_994_; size_t v___x_995_; uint8_t v___x_996_; 
v_a_992_ = lean_ctor_get(v___x_991_, 0);
lean_inc(v_a_992_);
v_a_993_ = lean_ctor_get(v___x_991_, 1);
lean_inc(v_a_993_);
lean_dec_ref_known(v___x_991_, 2);
v___x_994_ = lean_ptr_addr(v_type_968_);
v___x_995_ = lean_ptr_addr(v_a_986_);
v___x_996_ = lean_usize_dec_eq(v___x_994_, v___x_995_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; lean_object* v___x_998_; 
lean_inc(v_declName_967_);
v___x_997_ = l_Lean_Expr_letE___override(v_declName_967_, v_a_986_, v_a_989_, v_a_992_, v_nondep_971_);
v___x_998_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_997_, v_a_993_);
return v___x_998_;
}
else
{
size_t v___x_999_; size_t v___x_1000_; uint8_t v___x_1001_; 
v___x_999_ = lean_ptr_addr(v_value_969_);
v___x_1000_ = lean_ptr_addr(v_a_989_);
v___x_1001_ = lean_usize_dec_eq(v___x_999_, v___x_1000_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
lean_inc(v_declName_967_);
v___x_1002_ = l_Lean_Expr_letE___override(v_declName_967_, v_a_986_, v_a_989_, v_a_992_, v_nondep_971_);
v___x_1003_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_1002_, v_a_993_);
return v___x_1003_;
}
else
{
size_t v___x_1004_; size_t v___x_1005_; uint8_t v___x_1006_; 
v___x_1004_ = lean_ptr_addr(v_body_970_);
v___x_1005_ = lean_ptr_addr(v_a_992_);
v___x_1006_ = lean_usize_dec_eq(v___x_1004_, v___x_1005_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
lean_inc(v_declName_967_);
v___x_1007_ = l_Lean_Expr_letE___override(v_declName_967_, v_a_986_, v_a_989_, v_a_992_, v_nondep_971_);
v___x_1008_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_1007_, v_a_993_);
return v___x_1008_;
}
else
{
lean_object* v___x_1009_; 
lean_dec(v_a_992_);
lean_dec(v_a_989_);
lean_dec(v_a_986_);
lean_inc_ref(v_e_829_);
v___x_1009_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v_e_829_, v_a_993_);
return v___x_1009_;
}
}
}
}
else
{
lean_dec(v_a_989_);
lean_dec(v_a_986_);
lean_dec_ref_known(v_e_829_, 4);
return v___x_991_;
}
}
else
{
lean_dec(v_a_986_);
lean_dec_ref_known(v_e_829_, 4);
return v___x_988_;
}
}
else
{
lean_dec_ref_known(v_e_829_, 4);
return v___x_985_;
}
}
}
}
case 10:
{
lean_object* v_data_1010_; lean_object* v_expr_1011_; lean_object* v_map_1012_; lean_object* v_set_1013_; lean_object* v___x_1014_; 
v_data_1010_ = lean_ctor_get(v_e_829_, 0);
v_expr_1011_ = lean_ctor_get(v_e_829_, 1);
v_map_1012_ = lean_ctor_get(v_a_831_, 0);
v_set_1013_ = lean_ctor_get(v_a_831_, 1);
v___x_1014_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_1012_, v_e_829_);
if (lean_obj_tag(v___x_1014_) == 1)
{
lean_object* v_val_1015_; lean_object* v___x_1016_; 
lean_dec_ref_known(v_e_829_, 2);
v_val_1015_ = lean_ctor_get(v___x_1014_, 0);
lean_inc(v_val_1015_);
lean_dec_ref_known(v___x_1014_, 1);
v___x_1016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1016_, 0, v_val_1015_);
lean_ctor_set(v___x_1016_, 1, v_a_831_);
return v___x_1016_;
}
else
{
lean_object* v___x_1017_; uint64_t v___x_1018_; size_t v___x_1019_; lean_object* v___x_1020_; size_t v___x_1021_; size_t v___x_1022_; uint8_t v___x_1023_; 
lean_dec(v___x_1014_);
v___x_1017_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1018_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_829_);
v___x_1019_ = lean_uint64_to_usize(v___x_1018_);
v___x_1020_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_1013_, v___x_1019_, v_e_829_, v___x_1017_);
v___x_1021_ = lean_ptr_addr(v___x_1020_);
v___x_1022_ = lean_ptr_addr(v___x_1017_);
v___x_1023_ = lean_usize_dec_eq(v___x_1021_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; 
lean_dec_ref_known(v_e_829_, 2);
v___x_1024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1020_);
lean_ctor_set(v___x_1024_, 1, v_a_831_);
return v___x_1024_;
}
else
{
lean_object* v___x_1025_; 
lean_dec_ref(v___x_1020_);
lean_inc_ref(v_expr_1011_);
v___x_1025_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_expr_1011_, v_a_830_, v_a_831_);
if (lean_ptr_tag(v___x_1025_) == 0)
{
lean_object* v_a_1026_; lean_object* v_a_1027_; size_t v___x_1028_; size_t v___x_1029_; uint8_t v___x_1030_; 
v_a_1026_ = lean_ctor_get(v___x_1025_, 0);
lean_inc(v_a_1026_);
v_a_1027_ = lean_ctor_get(v___x_1025_, 1);
lean_inc(v_a_1027_);
lean_dec_ref_known(v___x_1025_, 2);
v___x_1028_ = lean_ptr_addr(v_expr_1011_);
v___x_1029_ = lean_ptr_addr(v_a_1026_);
v___x_1030_ = lean_usize_dec_eq(v___x_1028_, v___x_1029_);
if (v___x_1030_ == 0)
{
lean_object* v___x_1031_; lean_object* v___x_1032_; 
lean_inc(v_data_1010_);
v___x_1031_ = l_Lean_Expr_mdata___override(v_data_1010_, v_a_1026_);
v___x_1032_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_1031_, v_a_1027_);
return v___x_1032_;
}
else
{
lean_object* v___x_1033_; 
lean_dec(v_a_1026_);
lean_inc_ref(v_e_829_);
v___x_1033_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v_e_829_, v_a_1027_);
return v___x_1033_;
}
}
else
{
lean_dec_ref_known(v_e_829_, 2);
return v___x_1025_;
}
}
}
}
case 11:
{
lean_object* v_typeName_1034_; lean_object* v_idx_1035_; lean_object* v_struct_1036_; lean_object* v_map_1037_; lean_object* v_set_1038_; lean_object* v___x_1039_; 
v_typeName_1034_ = lean_ctor_get(v_e_829_, 0);
v_idx_1035_ = lean_ctor_get(v_e_829_, 1);
v_struct_1036_ = lean_ctor_get(v_e_829_, 2);
v_map_1037_ = lean_ctor_get(v_a_831_, 0);
v_set_1038_ = lean_ctor_get(v_a_831_, 1);
v___x_1039_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_1037_, v_e_829_);
if (lean_obj_tag(v___x_1039_) == 1)
{
lean_object* v_val_1040_; lean_object* v___x_1041_; 
lean_dec_ref_known(v_e_829_, 3);
v_val_1040_ = lean_ctor_get(v___x_1039_, 0);
lean_inc(v_val_1040_);
lean_dec_ref_known(v___x_1039_, 1);
v___x_1041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1041_, 0, v_val_1040_);
lean_ctor_set(v___x_1041_, 1, v_a_831_);
return v___x_1041_;
}
else
{
lean_object* v___x_1042_; uint64_t v___x_1043_; size_t v___x_1044_; lean_object* v___x_1045_; size_t v___x_1046_; size_t v___x_1047_; uint8_t v___x_1048_; 
lean_dec(v___x_1039_);
v___x_1042_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1043_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_829_);
v___x_1044_ = lean_uint64_to_usize(v___x_1043_);
v___x_1045_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_1038_, v___x_1044_, v_e_829_, v___x_1042_);
v___x_1046_ = lean_ptr_addr(v___x_1045_);
v___x_1047_ = lean_ptr_addr(v___x_1042_);
v___x_1048_ = lean_usize_dec_eq(v___x_1046_, v___x_1047_);
if (v___x_1048_ == 0)
{
lean_object* v___x_1049_; 
lean_dec_ref_known(v_e_829_, 3);
v___x_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1045_);
lean_ctor_set(v___x_1049_, 1, v_a_831_);
return v___x_1049_;
}
else
{
uint8_t v_checkProj_1050_; 
lean_dec_ref(v___x_1045_);
v_checkProj_1050_ = lean_ctor_get_uint8(v_a_830_, sizeof(void*)*1 + 1);
if (v_checkProj_1050_ == 0)
{
lean_object* v___x_1051_; 
lean_inc_ref(v_struct_1036_);
v___x_1051_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_struct_1036_, v_a_830_, v_a_831_);
if (lean_ptr_tag(v___x_1051_) == 0)
{
lean_object* v_a_1052_; lean_object* v_a_1053_; size_t v___x_1054_; size_t v___x_1055_; uint8_t v___x_1056_; 
v_a_1052_ = lean_ctor_get(v___x_1051_, 0);
lean_inc(v_a_1052_);
v_a_1053_ = lean_ctor_get(v___x_1051_, 1);
lean_inc(v_a_1053_);
lean_dec_ref_known(v___x_1051_, 2);
v___x_1054_ = lean_ptr_addr(v_struct_1036_);
v___x_1055_ = lean_ptr_addr(v_a_1052_);
v___x_1056_ = lean_usize_dec_eq(v___x_1054_, v___x_1055_);
if (v___x_1056_ == 0)
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
lean_inc(v_idx_1035_);
lean_inc(v_typeName_1034_);
v___x_1057_ = l_Lean_Expr_proj___override(v_typeName_1034_, v_idx_1035_, v_a_1052_);
v___x_1058_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v___x_1057_, v_a_1053_);
return v___x_1058_;
}
else
{
lean_object* v___x_1059_; 
lean_dec(v_a_1052_);
lean_inc_ref(v_e_829_);
v___x_1059_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_829_, v_e_829_, v_a_1053_);
return v___x_1059_;
}
}
else
{
lean_dec_ref_known(v_e_829_, 3);
return v___x_1051_;
}
}
else
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
lean_dec_ref_known(v_e_829_, 3);
v___x_1060_ = lean_box(0);
v___x_1061_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
lean_ctor_set(v___x_1061_, 1, v_a_831_);
return v___x_1061_;
}
}
}
}
default: 
{
lean_object* v_map_1062_; lean_object* v_set_1063_; lean_object* v___x_1064_; 
v_map_1062_ = lean_ctor_get(v_a_831_, 0);
v_set_1063_ = lean_ctor_get(v_a_831_, 1);
v___x_1064_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(v_set_1063_, v_e_829_);
if (!lean_is_scalar(v___x_1064_))
{
lean_object* v_val_1077_; lean_object* v_fst_1078_; lean_object* v___x_1080_; uint8_t v_isShared_1081_; uint8_t v_isSharedCheck_1085_; 
lean_dec_ref(v_e_829_);
v_val_1077_ = lean_ctor_get(v___x_1064_, 0);
lean_inc(v_val_1077_);
lean_dec_ref_known(v___x_1064_, 1);
v_fst_1078_ = lean_ctor_get(v_val_1077_, 0);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_val_1077_);
if (v_isSharedCheck_1085_ == 0)
{
lean_object* v_unused_1086_; 
v_unused_1086_ = lean_ctor_get(v_val_1077_, 1);
lean_dec(v_unused_1086_);
v___x_1080_ = v_val_1077_;
v_isShared_1081_ = v_isSharedCheck_1085_;
goto v_resetjp_1079_;
}
else
{
lean_inc(v_fst_1078_);
lean_dec(v_val_1077_);
v___x_1080_ = lean_box(0);
v_isShared_1081_ = v_isSharedCheck_1085_;
goto v_resetjp_1079_;
}
v_resetjp_1079_:
{
lean_object* v___x_1083_; 
if (v_isShared_1081_ == 0)
{
lean_ctor_set(v___x_1080_, 1, v_a_831_);
v___x_1083_ = v___x_1080_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v_fst_1078_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v_a_831_);
v___x_1083_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
return v___x_1083_;
}
}
}
else
{
lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1074_; 
lean_inc_ref(v_set_1063_);
lean_inc_ref(v_map_1062_);
v_isSharedCheck_1074_ = !lean_is_exclusive(v_a_831_);
if (v_isSharedCheck_1074_ == 0)
{
lean_object* v_unused_1075_; lean_object* v_unused_1076_; 
v_unused_1075_ = lean_ctor_get(v_a_831_, 1);
lean_dec(v_unused_1075_);
v_unused_1076_ = lean_ctor_get(v_a_831_, 0);
lean_dec(v_unused_1076_);
v___x_1066_ = v_a_831_;
v_isShared_1067_ = v_isSharedCheck_1074_;
goto v_resetjp_1065_;
}
else
{
lean_dec(v_a_831_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1074_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1071_; 
v___x_1068_ = lean_box(0);
lean_inc_ref(v_e_829_);
v___x_1069_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_set_1063_, v_e_829_, v___x_1068_);
if (v_isShared_1067_ == 0)
{
lean_ctor_set(v___x_1066_, 1, v___x_1069_);
v___x_1071_ = v___x_1066_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v_map_1062_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v___x_1069_);
v___x_1071_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
lean_object* v___x_1072_; 
v___x_1072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1072_, 0, v_e_829_);
lean_ctor_set(v___x_1072_, 1, v___x_1071_);
return v___x_1072_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go___boxed(lean_object* v_e_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_e_1087_, v_a_1088_, v_a_1089_);
lean_dec_ref(v_a_1088_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0(lean_object* v_00_u03b2_1091_, lean_object* v_x_1092_, lean_object* v_x_1093_){
_start:
{
lean_object* v___x_1094_; 
v___x_1094_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(v_x_1092_, v_x_1093_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___boxed(lean_object* v_00_u03b2_1095_, lean_object* v_x_1096_, lean_object* v_x_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0(v_00_u03b2_1095_, v_x_1096_, v_x_1097_);
lean_dec_ref(v_x_1097_);
lean_dec_ref(v_x_1096_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1(lean_object* v_00_u03b2_1099_, lean_object* v_m_1100_, lean_object* v_a_1101_){
_start:
{
lean_object* v___x_1102_; 
v___x_1102_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_m_1100_, v_a_1101_);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___boxed(lean_object* v_00_u03b2_1103_, lean_object* v_m_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v_res_1106_; 
v_res_1106_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1(v_00_u03b2_1103_, v_m_1104_, v_a_1105_);
lean_dec_ref(v_a_1105_);
lean_dec_ref(v_m_1104_);
return v_res_1106_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0(lean_object* v_00_u03b2_1107_, lean_object* v_x_1108_, size_t v_x_1109_, lean_object* v_x_1110_){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg(v_x_1108_, v_x_1109_, v_x_1110_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1112_, lean_object* v_x_1113_, lean_object* v_x_1114_, lean_object* v_x_1115_){
_start:
{
size_t v_x_7707__boxed_1116_; lean_object* v_res_1117_; 
v_x_7707__boxed_1116_ = lean_unbox_usize(v_x_1114_);
lean_dec(v_x_1114_);
v_res_1117_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0(v_00_u03b2_1112_, v_x_1113_, v_x_7707__boxed_1116_, v_x_1115_);
lean_dec_ref(v_x_1115_);
lean_dec_ref(v_x_1113_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2(lean_object* v_00_u03b2_1118_, lean_object* v_a_1119_, lean_object* v_x_1120_){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg(v_a_1119_, v_x_1120_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1122_, lean_object* v_a_1123_, lean_object* v_x_1124_){
_start:
{
lean_object* v_res_1125_; 
v_res_1125_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2(v_00_u03b2_1122_, v_a_1123_, v_x_1124_);
lean_dec(v_x_1124_);
lean_dec_ref(v_a_1123_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1126_, lean_object* v_keys_1127_, lean_object* v_vals_1128_, lean_object* v_heq_1129_, lean_object* v_i_1130_, lean_object* v_k_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(v_keys_1127_, v_vals_1128_, v_i_1130_, v_k_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1133_, lean_object* v_keys_1134_, lean_object* v_vals_1135_, lean_object* v_heq_1136_, lean_object* v_i_1137_, lean_object* v_k_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1(v_00_u03b2_1133_, v_keys_1134_, v_vals_1135_, v_heq_1136_, v_i_1137_, v_k_1138_);
lean_dec_ref(v_k_1138_);
lean_dec_ref(v_vals_1135_);
lean_dec_ref(v_keys_1134_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlpha(lean_object* v_e_1140_, lean_object* v_cache_1141_, lean_object* v_ctx_1142_, lean_object* v_s_1143_){
_start:
{
lean_object* v___f_1144_; lean_object* v___f_1145_; lean_object* v___x_1146_; 
v___f_1144_ = ((lean_object*)(l_Lean_Meta_Sym_instBEqAlphaKey___closed__0));
v___f_1145_ = ((lean_object*)(l_Lean_Meta_Sym_instHashableAlphaKey___closed__0));
lean_inc_ref(v_e_1140_);
v___x_1146_ = l_Lean_PersistentHashMap_findEntry_x3f___redArg(v___f_1144_, v___f_1145_, v_s_1143_, v_e_1140_);
if (!lean_is_scalar(v___x_1146_))
{
lean_object* v_val_1170_; lean_object* v_fst_1171_; lean_object* v___x_1173_; uint8_t v_isShared_1174_; uint8_t v_isSharedCheck_1178_; 
lean_dec_ref(v_cache_1141_);
lean_dec_ref(v_e_1140_);
v_val_1170_ = lean_ctor_get(v___x_1146_, 0);
lean_inc(v_val_1170_);
lean_dec_ref_known(v___x_1146_, 1);
v_fst_1171_ = lean_ctor_get(v_val_1170_, 0);
v_isSharedCheck_1178_ = !lean_is_exclusive(v_val_1170_);
if (v_isSharedCheck_1178_ == 0)
{
lean_object* v_unused_1179_; 
v_unused_1179_ = lean_ctor_get(v_val_1170_, 1);
lean_dec(v_unused_1179_);
v___x_1173_ = v_val_1170_;
v_isShared_1174_ = v_isSharedCheck_1178_;
goto v_resetjp_1172_;
}
else
{
lean_inc(v_fst_1171_);
lean_dec(v_val_1170_);
v___x_1173_ = lean_box(0);
v_isShared_1174_ = v_isSharedCheck_1178_;
goto v_resetjp_1172_;
}
v_resetjp_1172_:
{
lean_object* v___x_1176_; 
if (v_isShared_1174_ == 0)
{
lean_ctor_set(v___x_1173_, 1, v_s_1143_);
v___x_1176_ = v___x_1173_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v_fst_1171_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v_s_1143_);
v___x_1176_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
return v___x_1176_;
}
}
}
else
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1147_, 0, v_cache_1141_);
lean_ctor_set(v___x_1147_, 1, v_s_1143_);
v___x_1148_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_e_1140_, v_ctx_1142_, v___x_1147_);
if (lean_ptr_tag(v___x_1148_) == 0)
{
lean_object* v_a_1149_; lean_object* v_a_1150_; lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1158_; 
v_a_1149_ = lean_ctor_get(v___x_1148_, 1);
v_a_1150_ = lean_ctor_get(v___x_1148_, 0);
v_isSharedCheck_1158_ = !lean_is_exclusive(v___x_1148_);
if (v_isSharedCheck_1158_ == 0)
{
v___x_1152_ = v___x_1148_;
v_isShared_1153_ = v_isSharedCheck_1158_;
goto v_resetjp_1151_;
}
else
{
lean_inc(v_a_1149_);
lean_inc(v_a_1150_);
lean_dec(v___x_1148_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1158_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
lean_object* v_set_1154_; lean_object* v___x_1156_; 
v_set_1154_ = lean_ctor_get(v_a_1149_, 1);
lean_inc_ref(v_set_1154_);
lean_dec(v_a_1149_);
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 1, v_set_1154_);
v___x_1156_ = v___x_1152_;
goto v_reusejp_1155_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v_a_1150_);
lean_ctor_set(v_reuseFailAlloc_1157_, 1, v_set_1154_);
v___x_1156_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1155_;
}
v_reusejp_1155_:
{
return v___x_1156_;
}
}
}
else
{
lean_object* v_a_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1168_; 
v_a_1159_ = lean_ctor_get(v___x_1148_, 1);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1148_);
if (v_isSharedCheck_1168_ == 0)
{
lean_object* v_unused_1169_; 
v_unused_1169_ = lean_ctor_get(v___x_1148_, 0);
lean_dec(v_unused_1169_);
v___x_1161_ = v___x_1148_;
v_isShared_1162_ = v_isSharedCheck_1168_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_a_1159_);
lean_dec(v___x_1148_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1168_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v_map_1163_; lean_object* v_set_1164_; lean_object* v___x_1166_; 
v_map_1163_ = lean_ctor_get(v_a_1159_, 0);
lean_inc_ref(v_map_1163_);
v_set_1164_ = lean_ctor_get(v_a_1159_, 1);
lean_inc_ref(v_set_1164_);
lean_dec(v_a_1159_);
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 1, v_set_1164_);
lean_ctor_set(v___x_1161_, 0, v_map_1163_);
v___x_1166_ = v___x_1161_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_map_1163_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_set_1164_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlpha___boxed(lean_object* v_e_1180_, lean_object* v_cache_1181_, lean_object* v_ctx_1182_, lean_object* v_s_1183_){
_start:
{
lean_object* v_res_1184_; 
v_res_1184_ = l_Lean_Meta_Sym_shareCommonAlpha(v_e_1180_, v_cache_1181_, v_ctx_1182_, v_s_1183_);
lean_dec_ref(v_ctx_1182_);
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(lean_object* v_e_1185_, lean_object* v_a_1186_){
_start:
{
lean_object* v___x_1187_; uint64_t v___x_1188_; size_t v___x_1189_; lean_object* v___x_1190_; size_t v___x_1191_; size_t v___x_1192_; uint8_t v___x_1193_; 
v___x_1187_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1188_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1185_);
v___x_1189_ = lean_uint64_to_usize(v___x_1188_);
v___x_1190_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1186_, v___x_1189_, v_e_1185_, v___x_1187_);
v___x_1191_ = lean_ptr_addr(v___x_1190_);
v___x_1192_ = lean_ptr_addr(v___x_1187_);
v___x_1193_ = lean_usize_dec_eq(v___x_1191_, v___x_1192_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1194_; 
lean_dec_ref(v_e_1185_);
v___x_1194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1190_);
lean_ctor_set(v___x_1194_, 1, v_a_1186_);
return v___x_1194_;
}
else
{
lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
lean_dec_ref(v___x_1190_);
v___x_1195_ = lean_box(0);
lean_inc_ref(v_e_1185_);
v___x_1196_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_a_1186_, v_e_1185_, v___x_1195_);
v___x_1197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1197_, 0, v_e_1185_);
lean_ctor_set(v___x_1197_, 1, v___x_1196_);
return v___x_1197_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc(lean_object* v_e_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1198_, v_a_1200_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___boxed(lean_object* v_e_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_){
_start:
{
lean_object* v_res_1205_; 
v_res_1205_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc(v_e_1202_, v_a_1203_, v_a_1204_);
lean_dec_ref(v_a_1203_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visitInc(lean_object* v_e_1206_, lean_object* v_k_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_){
_start:
{
lean_object* v___f_1210_; lean_object* v___x_1211_; uint64_t v___x_1212_; size_t v___x_1213_; lean_object* v___x_1214_; size_t v___x_1215_; size_t v___x_1216_; uint8_t v___x_1217_; 
v___f_1210_ = ((lean_object*)(l_Lean_Meta_Sym_instBEqAlphaKey___closed__0));
v___x_1211_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1212_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1206_);
v___x_1213_ = lean_uint64_to_usize(v___x_1212_);
lean_inc_ref(v_a_1209_);
v___x_1214_ = l_Lean_PersistentHashMap_findKeyDAux___redArg(v___f_1210_, v_a_1209_, v___x_1213_, v_e_1206_, v___x_1211_);
v___x_1215_ = lean_ptr_addr(v___x_1214_);
v___x_1216_ = lean_ptr_addr(v___x_1211_);
v___x_1217_ = lean_usize_dec_eq(v___x_1215_, v___x_1216_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; 
lean_dec_ref(v_k_1207_);
v___x_1218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1214_);
lean_ctor_set(v___x_1218_, 1, v_a_1209_);
return v___x_1218_;
}
else
{
lean_object* v___x_1219_; 
lean_dec(v___x_1214_);
lean_inc_ref(v_a_1208_);
v___x_1219_ = lean_apply_2(v_k_1207_, v_a_1208_, v_a_1209_);
if (lean_ptr_tag(v___x_1219_) == 0)
{
lean_object* v_a_1220_; lean_object* v_a_1221_; lean_object* v___x_1222_; 
v_a_1220_ = lean_ctor_get(v___x_1219_, 0);
lean_inc(v_a_1220_);
v_a_1221_ = lean_ctor_get(v___x_1219_, 1);
lean_inc(v_a_1221_);
lean_dec_ref_known(v___x_1219_, 2);
v___x_1222_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_a_1220_, v_a_1221_);
return v___x_1222_;
}
else
{
return v___x_1219_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visitInc___boxed(lean_object* v_e_1223_, lean_object* v_k_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v_res_1227_; 
v_res_1227_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visitInc(v_e_1223_, v_k_1224_, v_a_1225_, v_a_1226_);
lean_dec_ref(v_a_1225_);
return v_res_1227_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0(void){
_start:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; 
v___x_1228_ = lean_box(0);
v___x_1229_ = lean_unsigned_to_nat(16u);
v___x_1230_ = lean_mk_array(v___x_1229_, v___x_1228_);
return v___x_1230_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1(void){
_start:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1231_ = lean_obj_once(&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0, &l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0_once, _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0);
v___x_1232_ = lean_unsigned_to_nat(0u);
v___x_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1232_);
lean_ctor_set(v___x_1233_, 1, v___x_1231_);
return v___x_1233_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(lean_object* v_e_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_){
_start:
{
switch(lean_ptr_tag(v_e_1234_))
{
case 4:
{
lean_object* v_declName_1237_; lean_object* v___x_1238_; uint64_t v___x_1239_; size_t v___x_1240_; lean_object* v___x_1241_; size_t v___x_1242_; size_t v___x_1243_; uint8_t v___x_1244_; 
v_declName_1237_ = lean_ctor_get(v_e_1234_, 0);
v___x_1238_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1239_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1234_);
v___x_1240_ = lean_uint64_to_usize(v___x_1239_);
v___x_1241_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1236_, v___x_1240_, v_e_1234_, v___x_1238_);
v___x_1242_ = lean_ptr_addr(v___x_1241_);
v___x_1243_ = lean_ptr_addr(v___x_1238_);
v___x_1244_ = lean_usize_dec_eq(v___x_1242_, v___x_1243_);
if (v___x_1244_ == 0)
{
lean_object* v___x_1245_; 
lean_dec_ref_known(v_e_1234_, 2);
v___x_1245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1241_);
lean_ctor_set(v___x_1245_, 1, v_a_1236_);
return v___x_1245_;
}
else
{
uint8_t v___x_1246_; 
lean_dec_ref(v___x_1241_);
lean_inc(v_declName_1237_);
v___x_1246_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_isReducible(v_a_1235_, v_declName_1237_);
if (v___x_1246_ == 0)
{
lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1247_ = lean_box(0);
lean_inc_ref(v_e_1234_);
v___x_1248_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_a_1236_, v_e_1234_, v___x_1247_);
v___x_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1249_, 0, v_e_1234_);
lean_ctor_set(v___x_1249_, 1, v___x_1248_);
return v___x_1249_;
}
else
{
lean_object* v___x_1250_; lean_object* v___x_1251_; 
lean_dec_ref_known(v_e_1234_, 2);
v___x_1250_ = lean_obj_once(&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1, &l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1_once, _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1);
v___x_1251_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1251_, 0, v___x_1250_);
lean_ctor_set(v___x_1251_, 1, v_a_1236_);
return v___x_1251_;
}
}
}
case 5:
{
lean_object* v_fn_1252_; lean_object* v_arg_1253_; lean_object* v___x_1254_; uint64_t v___x_1255_; size_t v___x_1256_; lean_object* v___x_1257_; size_t v___x_1258_; size_t v___x_1259_; uint8_t v___x_1260_; 
v_fn_1252_ = lean_ctor_get(v_e_1234_, 0);
v_arg_1253_ = lean_ctor_get(v_e_1234_, 1);
v___x_1254_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1255_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1234_);
v___x_1256_ = lean_uint64_to_usize(v___x_1255_);
v___x_1257_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1236_, v___x_1256_, v_e_1234_, v___x_1254_);
v___x_1258_ = lean_ptr_addr(v___x_1257_);
v___x_1259_ = lean_ptr_addr(v___x_1254_);
v___x_1260_ = lean_usize_dec_eq(v___x_1258_, v___x_1259_);
if (v___x_1260_ == 0)
{
lean_object* v___x_1261_; 
lean_dec_ref_known(v_e_1234_, 2);
v___x_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1261_, 0, v___x_1257_);
lean_ctor_set(v___x_1261_, 1, v_a_1236_);
return v___x_1261_;
}
else
{
lean_object* v___x_1262_; 
lean_dec_ref(v___x_1257_);
lean_inc_ref(v_fn_1252_);
v___x_1262_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_fn_1252_, v_a_1235_, v_a_1236_);
if (lean_ptr_tag(v___x_1262_) == 0)
{
lean_object* v_a_1263_; lean_object* v_a_1264_; lean_object* v___x_1265_; 
v_a_1263_ = lean_ctor_get(v___x_1262_, 0);
lean_inc(v_a_1263_);
v_a_1264_ = lean_ctor_get(v___x_1262_, 1);
lean_inc(v_a_1264_);
lean_dec_ref_known(v___x_1262_, 2);
lean_inc_ref(v_arg_1253_);
v___x_1265_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_arg_1253_, v_a_1235_, v_a_1264_);
if (lean_ptr_tag(v___x_1265_) == 0)
{
lean_object* v_a_1266_; lean_object* v_a_1267_; size_t v___x_1268_; size_t v___x_1269_; uint8_t v___x_1270_; 
v_a_1266_ = lean_ctor_get(v___x_1265_, 0);
lean_inc(v_a_1266_);
v_a_1267_ = lean_ctor_get(v___x_1265_, 1);
lean_inc(v_a_1267_);
lean_dec_ref_known(v___x_1265_, 2);
v___x_1268_ = lean_ptr_addr(v_fn_1252_);
v___x_1269_ = lean_ptr_addr(v_a_1263_);
v___x_1270_ = lean_usize_dec_eq(v___x_1268_, v___x_1269_);
if (v___x_1270_ == 0)
{
lean_object* v___x_1271_; lean_object* v___x_1272_; 
lean_dec_ref_known(v_e_1234_, 2);
v___x_1271_ = l_Lean_Expr_app___override(v_a_1263_, v_a_1266_);
v___x_1272_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1271_, v_a_1267_);
return v___x_1272_;
}
else
{
size_t v___x_1273_; size_t v___x_1274_; uint8_t v___x_1275_; 
v___x_1273_ = lean_ptr_addr(v_arg_1253_);
v___x_1274_ = lean_ptr_addr(v_a_1266_);
v___x_1275_ = lean_usize_dec_eq(v___x_1273_, v___x_1274_);
if (v___x_1275_ == 0)
{
lean_object* v___x_1276_; lean_object* v___x_1277_; 
lean_dec_ref_known(v_e_1234_, 2);
v___x_1276_ = l_Lean_Expr_app___override(v_a_1263_, v_a_1266_);
v___x_1277_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1276_, v_a_1267_);
return v___x_1277_;
}
else
{
lean_object* v___x_1278_; 
lean_dec(v_a_1266_);
lean_dec(v_a_1263_);
v___x_1278_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1234_, v_a_1267_);
return v___x_1278_;
}
}
}
else
{
lean_dec(v_a_1263_);
lean_dec_ref_known(v_e_1234_, 2);
return v___x_1265_;
}
}
else
{
lean_dec_ref_known(v_e_1234_, 2);
return v___x_1262_;
}
}
}
case 6:
{
lean_object* v_binderName_1279_; lean_object* v_binderType_1280_; lean_object* v_body_1281_; uint8_t v_binderInfo_1282_; lean_object* v___x_1283_; uint64_t v___x_1284_; size_t v___x_1285_; lean_object* v___x_1286_; size_t v___x_1287_; size_t v___x_1288_; uint8_t v___x_1289_; 
v_binderName_1279_ = lean_ctor_get(v_e_1234_, 0);
v_binderType_1280_ = lean_ctor_get(v_e_1234_, 1);
v_body_1281_ = lean_ctor_get(v_e_1234_, 2);
v_binderInfo_1282_ = lean_ctor_get_uint8(v_e_1234_, sizeof(void*)*3 + 8);
v___x_1283_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1284_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1234_);
v___x_1285_ = lean_uint64_to_usize(v___x_1284_);
v___x_1286_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1236_, v___x_1285_, v_e_1234_, v___x_1283_);
v___x_1287_ = lean_ptr_addr(v___x_1286_);
v___x_1288_ = lean_ptr_addr(v___x_1283_);
v___x_1289_ = lean_usize_dec_eq(v___x_1287_, v___x_1288_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; 
lean_dec_ref_known(v_e_1234_, 3);
v___x_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1286_);
lean_ctor_set(v___x_1290_, 1, v_a_1236_);
return v___x_1290_;
}
else
{
lean_object* v___x_1291_; 
lean_dec_ref(v___x_1286_);
lean_inc_ref(v_binderType_1280_);
v___x_1291_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_binderType_1280_, v_a_1235_, v_a_1236_);
if (lean_ptr_tag(v___x_1291_) == 0)
{
lean_object* v_a_1292_; lean_object* v_a_1293_; lean_object* v___x_1294_; 
v_a_1292_ = lean_ctor_get(v___x_1291_, 0);
lean_inc(v_a_1292_);
v_a_1293_ = lean_ctor_get(v___x_1291_, 1);
lean_inc(v_a_1293_);
lean_dec_ref_known(v___x_1291_, 2);
lean_inc_ref(v_body_1281_);
v___x_1294_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_body_1281_, v_a_1235_, v_a_1293_);
if (lean_ptr_tag(v___x_1294_) == 0)
{
lean_object* v_a_1295_; lean_object* v_a_1296_; size_t v___x_1297_; size_t v___x_1298_; uint8_t v___x_1299_; 
v_a_1295_ = lean_ctor_get(v___x_1294_, 0);
lean_inc(v_a_1295_);
v_a_1296_ = lean_ctor_get(v___x_1294_, 1);
lean_inc(v_a_1296_);
lean_dec_ref_known(v___x_1294_, 2);
v___x_1297_ = lean_ptr_addr(v_binderType_1280_);
v___x_1298_ = lean_ptr_addr(v_a_1292_);
v___x_1299_ = lean_usize_dec_eq(v___x_1297_, v___x_1298_);
if (v___x_1299_ == 0)
{
lean_object* v___x_1300_; lean_object* v___x_1301_; 
lean_inc(v_binderName_1279_);
lean_dec_ref_known(v_e_1234_, 3);
v___x_1300_ = l_Lean_Expr_lam___override(v_binderName_1279_, v_a_1292_, v_a_1295_, v_binderInfo_1282_);
v___x_1301_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1300_, v_a_1296_);
return v___x_1301_;
}
else
{
size_t v___x_1302_; size_t v___x_1303_; uint8_t v___x_1304_; 
v___x_1302_ = lean_ptr_addr(v_body_1281_);
v___x_1303_ = lean_ptr_addr(v_a_1295_);
v___x_1304_ = lean_usize_dec_eq(v___x_1302_, v___x_1303_);
if (v___x_1304_ == 0)
{
lean_object* v___x_1305_; lean_object* v___x_1306_; 
lean_inc(v_binderName_1279_);
lean_dec_ref_known(v_e_1234_, 3);
v___x_1305_ = l_Lean_Expr_lam___override(v_binderName_1279_, v_a_1292_, v_a_1295_, v_binderInfo_1282_);
v___x_1306_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1305_, v_a_1296_);
return v___x_1306_;
}
else
{
uint8_t v___x_1307_; 
v___x_1307_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1282_, v_binderInfo_1282_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1308_; lean_object* v___x_1309_; 
lean_inc(v_binderName_1279_);
lean_dec_ref_known(v_e_1234_, 3);
v___x_1308_ = l_Lean_Expr_lam___override(v_binderName_1279_, v_a_1292_, v_a_1295_, v_binderInfo_1282_);
v___x_1309_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1308_, v_a_1296_);
return v___x_1309_;
}
else
{
lean_object* v___x_1310_; 
lean_dec(v_a_1295_);
lean_dec(v_a_1292_);
v___x_1310_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1234_, v_a_1296_);
return v___x_1310_;
}
}
}
}
else
{
lean_dec(v_a_1292_);
lean_dec_ref_known(v_e_1234_, 3);
return v___x_1294_;
}
}
else
{
lean_dec_ref_known(v_e_1234_, 3);
return v___x_1291_;
}
}
}
case 7:
{
lean_object* v_binderName_1311_; lean_object* v_binderType_1312_; lean_object* v_body_1313_; uint8_t v_binderInfo_1314_; lean_object* v___x_1315_; uint64_t v___x_1316_; size_t v___x_1317_; lean_object* v___x_1318_; size_t v___x_1319_; size_t v___x_1320_; uint8_t v___x_1321_; 
v_binderName_1311_ = lean_ctor_get(v_e_1234_, 0);
v_binderType_1312_ = lean_ctor_get(v_e_1234_, 1);
v_body_1313_ = lean_ctor_get(v_e_1234_, 2);
v_binderInfo_1314_ = lean_ctor_get_uint8(v_e_1234_, sizeof(void*)*3 + 8);
v___x_1315_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1316_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1234_);
v___x_1317_ = lean_uint64_to_usize(v___x_1316_);
v___x_1318_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1236_, v___x_1317_, v_e_1234_, v___x_1315_);
v___x_1319_ = lean_ptr_addr(v___x_1318_);
v___x_1320_ = lean_ptr_addr(v___x_1315_);
v___x_1321_ = lean_usize_dec_eq(v___x_1319_, v___x_1320_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; 
lean_dec_ref_known(v_e_1234_, 3);
v___x_1322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1322_, 0, v___x_1318_);
lean_ctor_set(v___x_1322_, 1, v_a_1236_);
return v___x_1322_;
}
else
{
lean_object* v___x_1323_; 
lean_dec_ref(v___x_1318_);
lean_inc_ref(v_binderType_1312_);
v___x_1323_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_binderType_1312_, v_a_1235_, v_a_1236_);
if (lean_ptr_tag(v___x_1323_) == 0)
{
lean_object* v_a_1324_; lean_object* v_a_1325_; lean_object* v___x_1326_; 
v_a_1324_ = lean_ctor_get(v___x_1323_, 0);
lean_inc(v_a_1324_);
v_a_1325_ = lean_ctor_get(v___x_1323_, 1);
lean_inc(v_a_1325_);
lean_dec_ref_known(v___x_1323_, 2);
lean_inc_ref(v_body_1313_);
v___x_1326_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_body_1313_, v_a_1235_, v_a_1325_);
if (lean_ptr_tag(v___x_1326_) == 0)
{
lean_object* v_a_1327_; lean_object* v_a_1328_; size_t v___x_1329_; size_t v___x_1330_; uint8_t v___x_1331_; 
v_a_1327_ = lean_ctor_get(v___x_1326_, 0);
lean_inc(v_a_1327_);
v_a_1328_ = lean_ctor_get(v___x_1326_, 1);
lean_inc(v_a_1328_);
lean_dec_ref_known(v___x_1326_, 2);
v___x_1329_ = lean_ptr_addr(v_binderType_1312_);
v___x_1330_ = lean_ptr_addr(v_a_1324_);
v___x_1331_ = lean_usize_dec_eq(v___x_1329_, v___x_1330_);
if (v___x_1331_ == 0)
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
lean_inc(v_binderName_1311_);
lean_dec_ref_known(v_e_1234_, 3);
v___x_1332_ = l_Lean_Expr_forallE___override(v_binderName_1311_, v_a_1324_, v_a_1327_, v_binderInfo_1314_);
v___x_1333_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1332_, v_a_1328_);
return v___x_1333_;
}
else
{
size_t v___x_1334_; size_t v___x_1335_; uint8_t v___x_1336_; 
v___x_1334_ = lean_ptr_addr(v_body_1313_);
v___x_1335_ = lean_ptr_addr(v_a_1327_);
v___x_1336_ = lean_usize_dec_eq(v___x_1334_, v___x_1335_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1337_; lean_object* v___x_1338_; 
lean_inc(v_binderName_1311_);
lean_dec_ref_known(v_e_1234_, 3);
v___x_1337_ = l_Lean_Expr_forallE___override(v_binderName_1311_, v_a_1324_, v_a_1327_, v_binderInfo_1314_);
v___x_1338_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1337_, v_a_1328_);
return v___x_1338_;
}
else
{
uint8_t v___x_1339_; 
v___x_1339_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1314_, v_binderInfo_1314_);
if (v___x_1339_ == 0)
{
lean_object* v___x_1340_; lean_object* v___x_1341_; 
lean_inc(v_binderName_1311_);
lean_dec_ref_known(v_e_1234_, 3);
v___x_1340_ = l_Lean_Expr_forallE___override(v_binderName_1311_, v_a_1324_, v_a_1327_, v_binderInfo_1314_);
v___x_1341_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1340_, v_a_1328_);
return v___x_1341_;
}
else
{
lean_object* v___x_1342_; 
lean_dec(v_a_1327_);
lean_dec(v_a_1324_);
v___x_1342_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1234_, v_a_1328_);
return v___x_1342_;
}
}
}
}
else
{
lean_dec(v_a_1324_);
lean_dec_ref_known(v_e_1234_, 3);
return v___x_1326_;
}
}
else
{
lean_dec_ref_known(v_e_1234_, 3);
return v___x_1323_;
}
}
}
case 8:
{
lean_object* v_declName_1343_; lean_object* v_type_1344_; lean_object* v_value_1345_; lean_object* v_body_1346_; uint8_t v_nondep_1347_; lean_object* v___x_1348_; uint64_t v___x_1349_; size_t v___x_1350_; lean_object* v___x_1351_; size_t v___x_1352_; size_t v___x_1353_; uint8_t v___x_1354_; 
v_declName_1343_ = lean_ctor_get(v_e_1234_, 0);
v_type_1344_ = lean_ctor_get(v_e_1234_, 1);
v_value_1345_ = lean_ctor_get(v_e_1234_, 2);
v_body_1346_ = lean_ctor_get(v_e_1234_, 3);
v_nondep_1347_ = lean_ctor_get_uint8(v_e_1234_, sizeof(void*)*4 + 8);
v___x_1348_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1349_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1234_);
v___x_1350_ = lean_uint64_to_usize(v___x_1349_);
v___x_1351_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1236_, v___x_1350_, v_e_1234_, v___x_1348_);
v___x_1352_ = lean_ptr_addr(v___x_1351_);
v___x_1353_ = lean_ptr_addr(v___x_1348_);
v___x_1354_ = lean_usize_dec_eq(v___x_1352_, v___x_1353_);
if (v___x_1354_ == 0)
{
lean_object* v___x_1355_; 
lean_dec_ref_known(v_e_1234_, 4);
v___x_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1351_);
lean_ctor_set(v___x_1355_, 1, v_a_1236_);
return v___x_1355_;
}
else
{
lean_object* v___x_1356_; 
lean_dec_ref(v___x_1351_);
lean_inc_ref(v_type_1344_);
v___x_1356_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_type_1344_, v_a_1235_, v_a_1236_);
if (lean_ptr_tag(v___x_1356_) == 0)
{
lean_object* v_a_1357_; lean_object* v_a_1358_; lean_object* v___x_1359_; 
v_a_1357_ = lean_ctor_get(v___x_1356_, 0);
lean_inc(v_a_1357_);
v_a_1358_ = lean_ctor_get(v___x_1356_, 1);
lean_inc(v_a_1358_);
lean_dec_ref_known(v___x_1356_, 2);
lean_inc_ref(v_value_1345_);
v___x_1359_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_value_1345_, v_a_1235_, v_a_1358_);
if (lean_ptr_tag(v___x_1359_) == 0)
{
lean_object* v_a_1360_; lean_object* v_a_1361_; lean_object* v___x_1362_; 
v_a_1360_ = lean_ctor_get(v___x_1359_, 0);
lean_inc(v_a_1360_);
v_a_1361_ = lean_ctor_get(v___x_1359_, 1);
lean_inc(v_a_1361_);
lean_dec_ref_known(v___x_1359_, 2);
lean_inc_ref(v_body_1346_);
v___x_1362_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_body_1346_, v_a_1235_, v_a_1361_);
if (lean_ptr_tag(v___x_1362_) == 0)
{
lean_object* v_a_1363_; lean_object* v_a_1364_; size_t v___x_1365_; size_t v___x_1366_; uint8_t v___x_1367_; 
v_a_1363_ = lean_ctor_get(v___x_1362_, 0);
lean_inc(v_a_1363_);
v_a_1364_ = lean_ctor_get(v___x_1362_, 1);
lean_inc(v_a_1364_);
lean_dec_ref_known(v___x_1362_, 2);
v___x_1365_ = lean_ptr_addr(v_type_1344_);
v___x_1366_ = lean_ptr_addr(v_a_1357_);
v___x_1367_ = lean_usize_dec_eq(v___x_1365_, v___x_1366_);
if (v___x_1367_ == 0)
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
lean_inc(v_declName_1343_);
lean_dec_ref_known(v_e_1234_, 4);
v___x_1368_ = l_Lean_Expr_letE___override(v_declName_1343_, v_a_1357_, v_a_1360_, v_a_1363_, v_nondep_1347_);
v___x_1369_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1368_, v_a_1364_);
return v___x_1369_;
}
else
{
size_t v___x_1370_; size_t v___x_1371_; uint8_t v___x_1372_; 
v___x_1370_ = lean_ptr_addr(v_value_1345_);
v___x_1371_ = lean_ptr_addr(v_a_1360_);
v___x_1372_ = lean_usize_dec_eq(v___x_1370_, v___x_1371_);
if (v___x_1372_ == 0)
{
lean_object* v___x_1373_; lean_object* v___x_1374_; 
lean_inc(v_declName_1343_);
lean_dec_ref_known(v_e_1234_, 4);
v___x_1373_ = l_Lean_Expr_letE___override(v_declName_1343_, v_a_1357_, v_a_1360_, v_a_1363_, v_nondep_1347_);
v___x_1374_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1373_, v_a_1364_);
return v___x_1374_;
}
else
{
size_t v___x_1375_; size_t v___x_1376_; uint8_t v___x_1377_; 
v___x_1375_ = lean_ptr_addr(v_body_1346_);
v___x_1376_ = lean_ptr_addr(v_a_1363_);
v___x_1377_ = lean_usize_dec_eq(v___x_1375_, v___x_1376_);
if (v___x_1377_ == 0)
{
lean_object* v___x_1378_; lean_object* v___x_1379_; 
lean_inc(v_declName_1343_);
lean_dec_ref_known(v_e_1234_, 4);
v___x_1378_ = l_Lean_Expr_letE___override(v_declName_1343_, v_a_1357_, v_a_1360_, v_a_1363_, v_nondep_1347_);
v___x_1379_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1378_, v_a_1364_);
return v___x_1379_;
}
else
{
lean_object* v___x_1380_; 
lean_dec(v_a_1363_);
lean_dec(v_a_1360_);
lean_dec(v_a_1357_);
v___x_1380_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1234_, v_a_1364_);
return v___x_1380_;
}
}
}
}
else
{
lean_dec(v_a_1360_);
lean_dec(v_a_1357_);
lean_dec_ref_known(v_e_1234_, 4);
return v___x_1362_;
}
}
else
{
lean_dec(v_a_1357_);
lean_dec_ref_known(v_e_1234_, 4);
return v___x_1359_;
}
}
else
{
lean_dec_ref_known(v_e_1234_, 4);
return v___x_1356_;
}
}
}
case 10:
{
lean_object* v_data_1381_; lean_object* v_expr_1382_; lean_object* v___x_1383_; uint64_t v___x_1384_; size_t v___x_1385_; lean_object* v___x_1386_; size_t v___x_1387_; size_t v___x_1388_; uint8_t v___x_1389_; 
v_data_1381_ = lean_ctor_get(v_e_1234_, 0);
v_expr_1382_ = lean_ctor_get(v_e_1234_, 1);
v___x_1383_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1384_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1234_);
v___x_1385_ = lean_uint64_to_usize(v___x_1384_);
v___x_1386_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1236_, v___x_1385_, v_e_1234_, v___x_1383_);
v___x_1387_ = lean_ptr_addr(v___x_1386_);
v___x_1388_ = lean_ptr_addr(v___x_1383_);
v___x_1389_ = lean_usize_dec_eq(v___x_1387_, v___x_1388_);
if (v___x_1389_ == 0)
{
lean_object* v___x_1390_; 
lean_dec_ref_known(v_e_1234_, 2);
v___x_1390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1390_, 0, v___x_1386_);
lean_ctor_set(v___x_1390_, 1, v_a_1236_);
return v___x_1390_;
}
else
{
lean_object* v___x_1391_; 
lean_dec_ref(v___x_1386_);
lean_inc_ref(v_expr_1382_);
v___x_1391_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_expr_1382_, v_a_1235_, v_a_1236_);
if (lean_ptr_tag(v___x_1391_) == 0)
{
lean_object* v_a_1392_; lean_object* v_a_1393_; size_t v___x_1394_; size_t v___x_1395_; uint8_t v___x_1396_; 
v_a_1392_ = lean_ctor_get(v___x_1391_, 0);
lean_inc(v_a_1392_);
v_a_1393_ = lean_ctor_get(v___x_1391_, 1);
lean_inc(v_a_1393_);
lean_dec_ref_known(v___x_1391_, 2);
v___x_1394_ = lean_ptr_addr(v_expr_1382_);
v___x_1395_ = lean_ptr_addr(v_a_1392_);
v___x_1396_ = lean_usize_dec_eq(v___x_1394_, v___x_1395_);
if (v___x_1396_ == 0)
{
lean_object* v___x_1397_; lean_object* v___x_1398_; 
lean_inc(v_data_1381_);
lean_dec_ref_known(v_e_1234_, 2);
v___x_1397_ = l_Lean_Expr_mdata___override(v_data_1381_, v_a_1392_);
v___x_1398_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1397_, v_a_1393_);
return v___x_1398_;
}
else
{
lean_object* v___x_1399_; 
lean_dec(v_a_1392_);
v___x_1399_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1234_, v_a_1393_);
return v___x_1399_;
}
}
else
{
lean_dec_ref_known(v_e_1234_, 2);
return v___x_1391_;
}
}
}
case 11:
{
lean_object* v_typeName_1400_; lean_object* v_idx_1401_; lean_object* v_struct_1402_; lean_object* v___x_1403_; uint64_t v___x_1404_; size_t v___x_1405_; lean_object* v___x_1406_; size_t v___x_1407_; size_t v___x_1408_; uint8_t v___x_1409_; 
v_typeName_1400_ = lean_ctor_get(v_e_1234_, 0);
v_idx_1401_ = lean_ctor_get(v_e_1234_, 1);
v_struct_1402_ = lean_ctor_get(v_e_1234_, 2);
v___x_1403_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1404_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1234_);
v___x_1405_ = lean_uint64_to_usize(v___x_1404_);
v___x_1406_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1236_, v___x_1405_, v_e_1234_, v___x_1403_);
v___x_1407_ = lean_ptr_addr(v___x_1406_);
v___x_1408_ = lean_ptr_addr(v___x_1403_);
v___x_1409_ = lean_usize_dec_eq(v___x_1407_, v___x_1408_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1410_; 
lean_dec_ref_known(v_e_1234_, 3);
v___x_1410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1406_);
lean_ctor_set(v___x_1410_, 1, v_a_1236_);
return v___x_1410_;
}
else
{
uint8_t v_checkProj_1411_; 
lean_dec_ref(v___x_1406_);
v_checkProj_1411_ = lean_ctor_get_uint8(v_a_1235_, sizeof(void*)*1 + 1);
if (v_checkProj_1411_ == 0)
{
lean_object* v___x_1412_; 
lean_inc_ref(v_struct_1402_);
v___x_1412_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_struct_1402_, v_a_1235_, v_a_1236_);
if (lean_ptr_tag(v___x_1412_) == 0)
{
lean_object* v_a_1413_; lean_object* v_a_1414_; size_t v___x_1415_; size_t v___x_1416_; uint8_t v___x_1417_; 
v_a_1413_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_a_1413_);
v_a_1414_ = lean_ctor_get(v___x_1412_, 1);
lean_inc(v_a_1414_);
lean_dec_ref_known(v___x_1412_, 2);
v___x_1415_ = lean_ptr_addr(v_struct_1402_);
v___x_1416_ = lean_ptr_addr(v_a_1413_);
v___x_1417_ = lean_usize_dec_eq(v___x_1415_, v___x_1416_);
if (v___x_1417_ == 0)
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
lean_inc(v_idx_1401_);
lean_inc(v_typeName_1400_);
lean_dec_ref_known(v_e_1234_, 3);
v___x_1418_ = l_Lean_Expr_proj___override(v_typeName_1400_, v_idx_1401_, v_a_1413_);
v___x_1419_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1418_, v_a_1414_);
return v___x_1419_;
}
else
{
lean_object* v___x_1420_; 
lean_dec(v_a_1413_);
v___x_1420_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1234_, v_a_1414_);
return v___x_1420_;
}
}
else
{
lean_dec_ref_known(v_e_1234_, 3);
return v___x_1412_;
}
}
else
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
lean_dec_ref_known(v_e_1234_, 3);
v___x_1421_ = lean_obj_once(&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1, &l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1_once, _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1);
v___x_1422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1421_);
lean_ctor_set(v___x_1422_, 1, v_a_1236_);
return v___x_1422_;
}
}
}
default: 
{
lean_object* v___x_1423_; 
v___x_1423_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1234_, v_a_1236_);
return v___x_1423_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___boxed(lean_object* v_e_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_){
_start:
{
lean_object* v_res_1427_; 
v_res_1427_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_e_1424_, v_a_1425_, v_a_1426_);
lean_dec_ref(v_a_1425_);
return v_res_1427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlphaInc(lean_object* v_e_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_){
_start:
{
lean_object* v___x_1431_; 
v___x_1431_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_e_1428_, v_a_1429_, v_a_1430_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlphaInc___boxed(lean_object* v_e_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_){
_start:
{
lean_object* v_res_1435_; 
v_res_1435_ = l_Lean_Meta_Sym_shareCommonAlphaInc(v_e_1432_, v_a_1433_, v_a_1434_);
lean_dec_ref(v_a_1433_);
return v_res_1435_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Environment(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_ReducibilityAttrs(uint8_t builtin);
lean_object* runtime_initialize_Lean_ProjFns(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareCommon(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ReducibilityAttrs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy = _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy();
lean_mark_persistent(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_AlphaShareCommon(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
lean_object* initialize_Lean_Environment(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_ReducibilityAttrs(uint8_t builtin);
lean_object* initialize_Lean_ProjFns(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_AlphaShareCommon(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Environment(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ReducibilityAttrs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_AlphaShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_AlphaShareCommon(builtin);
}
#ifdef __cplusplus
}
#endif
