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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_getReducibilityStatusCore(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_isProjectionFn(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(lean_object* v_keys_227_, lean_object* v_k_228_, lean_object* v_miss_229_, size_t v_i_230_){
_start:
{
size_t v___x_231_; uint8_t v___x_232_; 
v___x_231_ = lean_array_size(v_keys_227_);
v___x_232_ = lean_usize_dec_lt(v_i_230_, v___x_231_);
if (v___x_232_ == 0)
{
lean_inc_ref(v_miss_229_);
return v_miss_229_;
}
else
{
lean_object* v_key_233_; uint8_t v___x_234_; 
v_key_233_ = lean_array_uget_borrowed(v_keys_227_, v_i_230_);
v___x_234_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_228_, v_key_233_);
if (v___x_234_ == 0)
{
size_t v___x_235_; size_t v___x_236_; 
v___x_235_ = ((size_t)1ULL);
v___x_236_ = lean_usize_add(v_i_230_, v___x_235_);
v_i_230_ = v___x_236_;
goto _start;
}
else
{
lean_inc(v_key_233_);
return v_key_233_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg___boxed(lean_object* v_keys_238_, lean_object* v_k_239_, lean_object* v_miss_240_, lean_object* v_i_241_){
_start:
{
size_t v_i_boxed_242_; lean_object* v_res_243_; 
v_i_boxed_242_ = lean_unbox_usize(v_i_241_);
lean_dec(v_i_241_);
v_res_243_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_keys_238_, v_k_239_, v_miss_240_, v_i_boxed_242_);
lean_dec_ref(v_miss_240_);
lean_dec_ref(v_k_239_);
lean_dec_ref(v_keys_238_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(lean_object* v_x_244_, size_t v_x_245_, lean_object* v_x_246_, lean_object* v_x_247_){
_start:
{
if (lean_ptr_tag(v_x_244_) == 0)
{
lean_object* v_es_248_; lean_object* v___x_249_; size_t v___x_250_; size_t v___x_251_; lean_object* v_j_252_; lean_object* v___x_253_; 
v_es_248_ = lean_ctor_get(v_x_244_, 0);
v___x_249_ = lean_box(2);
v___x_250_ = ((size_t)31ULL);
v___x_251_ = lean_usize_land(v_x_245_, v___x_250_);
v_j_252_ = lean_usize_to_nat(v___x_251_);
v___x_253_ = lean_array_get_borrowed(v___x_249_, v_es_248_, v_j_252_);
lean_dec(v_j_252_);
switch(lean_obj_tag(v___x_253_))
{
case 0:
{
lean_object* v_key_254_; uint8_t v___x_255_; 
v_key_254_ = lean_ctor_get(v___x_253_, 0);
v___x_255_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_246_, v_key_254_);
if (v___x_255_ == 0)
{
lean_inc_ref(v_x_247_);
return v_x_247_;
}
else
{
lean_inc(v_key_254_);
return v_key_254_;
}
}
case 1:
{
lean_object* v_node_256_; size_t v___x_257_; size_t v___x_258_; 
v_node_256_ = lean_ctor_get(v___x_253_, 0);
v___x_257_ = ((size_t)5ULL);
v___x_258_ = lean_usize_shift_right(v_x_245_, v___x_257_);
v_x_244_ = v_node_256_;
v_x_245_ = v___x_258_;
goto _start;
}
case 2:
{
lean_inc_ref(v_x_247_);
return v_x_247_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_260_; size_t v_i_261_; lean_object* v___x_262_; 
v_ks_260_ = lean_ctor_get(v_x_244_, 0);
v_i_261_ = ((size_t)0ULL);
v___x_262_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_ks_260_, v_x_246_, v_x_247_, v_i_261_);
return v___x_262_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg___boxed(lean_object* v_x_263_, lean_object* v_x_264_, lean_object* v_x_265_, lean_object* v_x_266_){
_start:
{
size_t v_x_1499__boxed_267_; lean_object* v_res_268_; 
v_x_1499__boxed_267_ = lean_unbox_usize(v_x_264_);
lean_dec(v_x_264_);
v_res_268_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_x_263_, v_x_1499__boxed_267_, v_x_265_, v_x_266_);
lean_dec_ref(v_x_266_);
lean_dec_ref(v_x_265_);
lean_dec_ref(v_x_263_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10___redArg(lean_object* v_x_269_, lean_object* v_x_270_, lean_object* v_x_271_, lean_object* v_x_272_){
_start:
{
lean_object* v_ks_273_; lean_object* v_vs_274_; lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_298_; 
v_ks_273_ = lean_ctor_get(v_x_269_, 0);
v_vs_274_ = lean_ctor_get(v_x_269_, 1);
v_isSharedCheck_298_ = !lean_is_exclusive(v_x_269_);
if (v_isSharedCheck_298_ == 0)
{
v___x_276_ = v_x_269_;
v_isShared_277_ = v_isSharedCheck_298_;
goto v_resetjp_275_;
}
else
{
lean_inc(v_vs_274_);
lean_inc(v_ks_273_);
lean_dec(v_x_269_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_298_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_278_ = lean_array_get_size(v_ks_273_);
v___x_279_ = lean_nat_dec_lt(v_x_270_, v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_283_; 
lean_dec(v_x_270_);
v___x_280_ = lean_array_push(v_ks_273_, v_x_271_);
v___x_281_ = lean_array_push(v_vs_274_, v_x_272_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 1, v___x_281_);
lean_ctor_set(v___x_276_, 0, v___x_280_);
v___x_283_ = v___x_276_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v___x_281_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
return v___x_283_;
}
}
else
{
lean_object* v_k_x27_285_; uint8_t v___x_286_; 
v_k_x27_285_ = lean_array_fget_borrowed(v_ks_273_, v_x_270_);
v___x_286_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_271_, v_k_x27_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_288_; 
if (v_isShared_277_ == 0)
{
v___x_288_ = v___x_276_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v_ks_273_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_vs_274_);
v___x_288_ = v_reuseFailAlloc_292_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_289_ = lean_unsigned_to_nat(1u);
v___x_290_ = lean_nat_add(v_x_270_, v___x_289_);
lean_dec(v_x_270_);
v_x_269_ = v___x_288_;
v_x_270_ = v___x_290_;
goto _start;
}
}
else
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_296_; 
v___x_293_ = lean_array_fset(v_ks_273_, v_x_270_, v_x_271_);
v___x_294_ = lean_array_fset(v_vs_274_, v_x_270_, v_x_272_);
lean_dec(v_x_270_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 1, v___x_294_);
lean_ctor_set(v___x_276_, 0, v___x_293_);
v___x_296_ = v___x_276_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v___x_293_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v___x_294_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
return v___x_296_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8___redArg(lean_object* v_n_299_, lean_object* v_k_300_, lean_object* v_v_301_){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10___redArg(v_n_299_, v___x_302_, v_k_300_, v_v_301_);
return v___x_303_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_304_; 
v___x_304_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_304_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(lean_object* v_x_305_, size_t v_x_306_, size_t v_x_307_, lean_object* v_x_308_, lean_object* v_x_309_){
_start:
{
if (lean_ptr_tag(v_x_305_) == 0)
{
lean_object* v_es_310_; size_t v___x_311_; size_t v___x_312_; lean_object* v_j_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v_es_310_ = lean_ctor_get(v_x_305_, 0);
v___x_311_ = ((size_t)31ULL);
v___x_312_ = lean_usize_land(v_x_306_, v___x_311_);
v_j_313_ = lean_usize_to_nat(v___x_312_);
v___x_314_ = lean_array_get_size(v_es_310_);
v___x_315_ = lean_nat_dec_lt(v_j_313_, v___x_314_);
if (v___x_315_ == 0)
{
lean_dec(v_j_313_);
lean_dec(v_x_309_);
lean_dec_ref(v_x_308_);
return v_x_305_;
}
else
{
lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_355_; 
lean_inc_ref(v_es_310_);
v_isSharedCheck_355_ = !lean_is_exclusive(v_x_305_);
if (v_isSharedCheck_355_ == 0)
{
lean_object* v_unused_356_; 
v_unused_356_ = lean_ctor_get(v_x_305_, 0);
lean_dec(v_unused_356_);
v___x_317_ = v_x_305_;
v_isShared_318_ = v_isSharedCheck_355_;
goto v_resetjp_316_;
}
else
{
lean_dec(v_x_305_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_355_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v_xs_319_; lean_object* v_v_320_; lean_object* v___x_321_; lean_object* v_xs_x27_322_; lean_object* v___y_324_; 
v_xs_319_ = lean_ensure_exclusive_array(v_es_310_);
v_v_320_ = lean_array_fget_borrowed(v_xs_319_, v_j_313_);
v___x_321_ = lean_box(0);
v_xs_x27_322_ = lean_array_fset_exclusive_no_dec(v_xs_319_, v_j_313_, v___x_321_);
switch(lean_obj_tag(v_v_320_))
{
case 0:
{
lean_object* v_key_329_; lean_object* v_val_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_340_; 
v_key_329_ = lean_ctor_get(v_v_320_, 0);
v_val_330_ = lean_ctor_get(v_v_320_, 1);
v_isSharedCheck_340_ = !lean_is_exclusive(v_v_320_);
if (v_isSharedCheck_340_ == 0)
{
v___x_332_ = v_v_320_;
v_isShared_333_ = v_isSharedCheck_340_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_val_330_);
lean_inc(v_key_329_);
lean_dec(v_v_320_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_340_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
uint8_t v___x_334_; 
v___x_334_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_308_, v_key_329_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; lean_object* v___x_336_; 
lean_del_object(v___x_332_);
v___x_335_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_329_, v_val_330_, v_x_308_, v_x_309_);
v___x_336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_336_, 0, v___x_335_);
v___y_324_ = v___x_336_;
goto v___jp_323_;
}
else
{
lean_object* v___x_338_; 
lean_dec(v_val_330_);
lean_dec(v_key_329_);
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 1, v_x_309_);
lean_ctor_set(v___x_332_, 0, v_x_308_);
v___x_338_ = v___x_332_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_x_308_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_x_309_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
v___y_324_ = v___x_338_;
goto v___jp_323_;
}
}
}
}
case 1:
{
lean_object* v_node_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_353_; 
v_node_341_ = lean_ctor_get(v_v_320_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v_v_320_);
if (v_isSharedCheck_353_ == 0)
{
v___x_343_ = v_v_320_;
v_isShared_344_ = v_isSharedCheck_353_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_node_341_);
lean_dec(v_v_320_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_353_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; size_t v___x_348_; lean_object* v___x_349_; lean_object* v___x_351_; 
v___x_345_ = ((size_t)5ULL);
v___x_346_ = lean_usize_shift_right(v_x_306_, v___x_345_);
v___x_347_ = ((size_t)1ULL);
v___x_348_ = lean_usize_add(v_x_307_, v___x_347_);
v___x_349_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_node_341_, v___x_346_, v___x_348_, v_x_308_, v_x_309_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 0, v___x_349_);
v___x_351_ = v___x_343_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v___x_349_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
v___y_324_ = v___x_351_;
goto v___jp_323_;
}
}
}
case 2:
{
lean_object* v___x_354_; 
v___x_354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_354_, 0, v_x_308_);
lean_ctor_set(v___x_354_, 1, v_x_309_);
v___y_324_ = v___x_354_;
goto v___jp_323_;
}
default: LEAN_UNREACHABLE();
}
v___jp_323_:
{
lean_object* v___x_325_; lean_object* v___x_327_; 
v___x_325_ = lean_array_fset(v_xs_x27_322_, v_j_313_, v___y_324_);
lean_dec(v_j_313_);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 0, v___x_325_);
v___x_327_ = v___x_317_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v___x_325_);
v___x_327_ = v_reuseFailAlloc_328_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
return v___x_327_;
}
}
}
}
}
else
{
lean_object* v_ks_357_; lean_object* v_vs_358_; lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_376_; 
v_ks_357_ = lean_ctor_get(v_x_305_, 0);
v_vs_358_ = lean_ctor_get(v_x_305_, 1);
v_isSharedCheck_376_ = !lean_is_exclusive(v_x_305_);
if (v_isSharedCheck_376_ == 0)
{
v___x_360_ = v_x_305_;
v_isShared_361_ = v_isSharedCheck_376_;
goto v_resetjp_359_;
}
else
{
lean_inc(v_vs_358_);
lean_inc(v_ks_357_);
lean_dec(v_x_305_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_376_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
lean_object* v___x_363_; 
if (v_isShared_361_ == 0)
{
v___x_363_ = v___x_360_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_ks_357_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_vs_358_);
v___x_363_ = v_reuseFailAlloc_375_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
lean_object* v_newNode_364_; size_t v___x_365_; uint8_t v___x_366_; 
v_newNode_364_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8___redArg(v___x_363_, v_x_308_, v_x_309_);
v___x_365_ = ((size_t)7ULL);
v___x_366_ = lean_usize_dec_le(v___x_365_, v_x_307_);
if (v___x_366_ == 0)
{
lean_object* v___x_367_; lean_object* v___x_368_; uint8_t v___x_369_; 
v___x_367_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_364_);
v___x_368_ = lean_unsigned_to_nat(4u);
v___x_369_ = lean_nat_dec_lt(v___x_367_, v___x_368_);
lean_dec(v___x_367_);
if (v___x_369_ == 0)
{
lean_object* v_ks_370_; lean_object* v_vs_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v_ks_370_ = lean_ctor_get(v_newNode_364_, 0);
lean_inc_ref(v_ks_370_);
v_vs_371_ = lean_ctor_get(v_newNode_364_, 1);
lean_inc_ref(v_vs_371_);
lean_dec_ref(v_newNode_364_);
v___x_372_ = lean_unsigned_to_nat(0u);
v___x_373_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___closed__0);
v___x_374_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg(v_x_307_, v_ks_370_, v_vs_371_, v___x_372_, v___x_373_);
lean_dec_ref(v_vs_371_);
lean_dec_ref(v_ks_370_);
return v___x_374_;
}
else
{
return v_newNode_364_;
}
}
else
{
return v_newNode_364_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg(size_t v_depth_377_, lean_object* v_keys_378_, lean_object* v_vals_379_, lean_object* v_i_380_, lean_object* v_entries_381_){
_start:
{
lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_382_ = lean_array_get_size(v_keys_378_);
v___x_383_ = lean_nat_dec_lt(v_i_380_, v___x_382_);
if (v___x_383_ == 0)
{
lean_dec(v_i_380_);
return v_entries_381_;
}
else
{
lean_object* v_k_384_; lean_object* v_v_385_; uint64_t v___x_386_; size_t v_h_387_; size_t v___x_388_; lean_object* v___x_389_; size_t v___x_390_; size_t v___x_391_; size_t v___x_392_; size_t v_h_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v_k_384_ = lean_array_fget_borrowed(v_keys_378_, v_i_380_);
v_v_385_ = lean_array_fget_borrowed(v_vals_379_, v_i_380_);
v___x_386_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_k_384_);
v_h_387_ = lean_uint64_to_usize(v___x_386_);
v___x_388_ = ((size_t)5ULL);
v___x_389_ = lean_unsigned_to_nat(1u);
v___x_390_ = ((size_t)1ULL);
v___x_391_ = lean_usize_sub(v_depth_377_, v___x_390_);
v___x_392_ = lean_usize_mul(v___x_388_, v___x_391_);
v_h_393_ = lean_usize_shift_right(v_h_387_, v___x_392_);
v___x_394_ = lean_nat_add(v_i_380_, v___x_389_);
lean_dec(v_i_380_);
lean_inc(v_v_385_);
lean_inc(v_k_384_);
v___x_395_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_entries_381_, v_h_393_, v_depth_377_, v_k_384_, v_v_385_);
v_i_380_ = v___x_394_;
v_entries_381_ = v___x_395_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg___boxed(lean_object* v_depth_397_, lean_object* v_keys_398_, lean_object* v_vals_399_, lean_object* v_i_400_, lean_object* v_entries_401_){
_start:
{
size_t v_depth_boxed_402_; lean_object* v_res_403_; 
v_depth_boxed_402_ = lean_unbox_usize(v_depth_397_);
lean_dec(v_depth_397_);
v_res_403_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg(v_depth_boxed_402_, v_keys_398_, v_vals_399_, v_i_400_, v_entries_401_);
lean_dec_ref(v_vals_399_);
lean_dec_ref(v_keys_398_);
return v_res_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg___boxed(lean_object* v_x_404_, lean_object* v_x_405_, lean_object* v_x_406_, lean_object* v_x_407_, lean_object* v_x_408_){
_start:
{
size_t v_x_1615__boxed_409_; size_t v_x_1616__boxed_410_; lean_object* v_res_411_; 
v_x_1615__boxed_409_ = lean_unbox_usize(v_x_405_);
lean_dec(v_x_405_);
v_x_1616__boxed_410_ = lean_unbox_usize(v_x_406_);
lean_dec(v_x_406_);
v_res_411_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_x_404_, v_x_1615__boxed_409_, v_x_1616__boxed_410_, v_x_407_, v_x_408_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(lean_object* v_x_412_, lean_object* v_x_413_, lean_object* v_x_414_){
_start:
{
uint64_t v___x_415_; size_t v___x_416_; size_t v___x_417_; lean_object* v___x_418_; 
v___x_415_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_x_413_);
v___x_416_ = lean_uint64_to_usize(v___x_415_);
v___x_417_ = ((size_t)1ULL);
v___x_418_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_x_412_, v___x_416_, v___x_417_, v_x_413_, v_x_414_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4___redArg(lean_object* v_a_419_, lean_object* v_b_420_, lean_object* v_x_421_){
_start:
{
if (!lean_is_scalar(v_x_421_))
{
lean_object* v_key_422_; lean_object* v_value_423_; lean_object* v_tail_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_438_; 
v_key_422_ = lean_ctor_get(v_x_421_, 0);
v_value_423_ = lean_ctor_get(v_x_421_, 1);
v_tail_424_ = lean_ctor_get(v_x_421_, 2);
v_isSharedCheck_438_ = !lean_is_exclusive(v_x_421_);
if (v_isSharedCheck_438_ == 0)
{
v___x_426_ = v_x_421_;
v_isShared_427_ = v_isSharedCheck_438_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_tail_424_);
lean_inc(v_value_423_);
lean_inc(v_key_422_);
lean_dec(v_x_421_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_438_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
size_t v___x_428_; size_t v___x_429_; uint8_t v___x_430_; 
v___x_428_ = lean_ptr_addr(v_key_422_);
v___x_429_ = lean_ptr_addr(v_a_419_);
v___x_430_ = lean_usize_dec_eq(v___x_428_, v___x_429_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; lean_object* v___x_433_; 
v___x_431_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4___redArg(v_a_419_, v_b_420_, v_tail_424_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 2, v___x_431_);
v___x_433_ = v___x_426_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v_key_422_);
lean_ctor_set(v_reuseFailAlloc_434_, 1, v_value_423_);
lean_ctor_set(v_reuseFailAlloc_434_, 2, v___x_431_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
return v___x_433_;
}
}
else
{
lean_object* v___x_436_; 
lean_dec(v_value_423_);
lean_dec(v_key_422_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 1, v_b_420_);
lean_ctor_set(v___x_426_, 0, v_a_419_);
v___x_436_ = v___x_426_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_a_419_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v_b_420_);
lean_ctor_set(v_reuseFailAlloc_437_, 2, v_tail_424_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
}
}
else
{
lean_dec(v_b_420_);
lean_dec_ref(v_a_419_);
return v_x_421_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6___redArg(lean_object* v_x_439_, lean_object* v_x_440_){
_start:
{
if (!lean_is_scalar(v_x_440_))
{
lean_object* v_key_441_; lean_object* v_value_442_; lean_object* v_tail_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_469_; 
v_key_441_ = lean_ctor_get(v_x_440_, 0);
v_value_442_ = lean_ctor_get(v_x_440_, 1);
v_tail_443_ = lean_ctor_get(v_x_440_, 2);
v_isSharedCheck_469_ = !lean_is_exclusive(v_x_440_);
if (v_isSharedCheck_469_ == 0)
{
v___x_445_ = v_x_440_;
v_isShared_446_ = v_isSharedCheck_469_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_tail_443_);
lean_inc(v_value_442_);
lean_inc(v_key_441_);
lean_dec(v_x_440_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_469_;
goto v_resetjp_444_;
}
v_resetjp_444_:
{
lean_object* v___x_447_; size_t v___x_448_; size_t v___x_449_; size_t v___x_450_; uint64_t v___x_451_; uint64_t v___x_452_; uint64_t v___x_453_; uint64_t v_fold_454_; uint64_t v___x_455_; uint64_t v___x_456_; uint64_t v___x_457_; size_t v___x_458_; size_t v___x_459_; size_t v___x_460_; size_t v___x_461_; size_t v___x_462_; lean_object* v___x_463_; lean_object* v___x_465_; 
v___x_447_ = lean_array_get_size(v_x_439_);
v___x_448_ = lean_ptr_addr(v_key_441_);
v___x_449_ = ((size_t)3ULL);
v___x_450_ = lean_usize_shift_right(v___x_448_, v___x_449_);
v___x_451_ = lean_usize_to_uint64(v___x_450_);
v___x_452_ = 32ULL;
v___x_453_ = lean_uint64_shift_right(v___x_451_, v___x_452_);
v_fold_454_ = lean_uint64_xor(v___x_451_, v___x_453_);
v___x_455_ = 16ULL;
v___x_456_ = lean_uint64_shift_right(v_fold_454_, v___x_455_);
v___x_457_ = lean_uint64_xor(v_fold_454_, v___x_456_);
v___x_458_ = lean_uint64_to_usize(v___x_457_);
v___x_459_ = lean_usize_of_nat(v___x_447_);
v___x_460_ = ((size_t)1ULL);
v___x_461_ = lean_usize_sub(v___x_459_, v___x_460_);
v___x_462_ = lean_usize_land(v___x_458_, v___x_461_);
v___x_463_ = lean_array_uget_borrowed(v_x_439_, v___x_462_);
lean_inc(v___x_463_);
if (v_isShared_446_ == 0)
{
lean_ctor_set(v___x_445_, 2, v___x_463_);
v___x_465_ = v___x_445_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v_key_441_);
lean_ctor_set(v_reuseFailAlloc_468_, 1, v_value_442_);
lean_ctor_set(v_reuseFailAlloc_468_, 2, v___x_463_);
v___x_465_ = v_reuseFailAlloc_468_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
lean_object* v___x_466_; 
v___x_466_ = lean_array_uset(v_x_439_, v___x_462_, v___x_465_);
v_x_439_ = v___x_466_;
v_x_440_ = v_tail_443_;
goto _start;
}
}
}
else
{
return v_x_439_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4___redArg(lean_object* v_i_470_, lean_object* v_source_471_, lean_object* v_target_472_){
_start:
{
lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_473_ = lean_array_get_size(v_source_471_);
v___x_474_ = lean_nat_dec_lt(v_i_470_, v___x_473_);
if (v___x_474_ == 0)
{
lean_dec_ref(v_source_471_);
lean_dec(v_i_470_);
return v_target_472_;
}
else
{
lean_object* v_xs_475_; lean_object* v_es_476_; lean_object* v___x_477_; lean_object* v_source_478_; lean_object* v_target_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
v_xs_475_ = lean_ensure_exclusive_array(v_source_471_);
v_es_476_ = lean_array_fget_borrowed(v_xs_475_, v_i_470_);
v___x_477_ = lean_box(0);
v_source_478_ = lean_array_fset_exclusive_no_dec(v_xs_475_, v_i_470_, v___x_477_);
v_target_479_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6___redArg(v_target_472_, v_es_476_);
v___x_480_ = lean_unsigned_to_nat(1u);
v___x_481_ = lean_nat_add(v_i_470_, v___x_480_);
lean_dec(v_i_470_);
v_i_470_ = v___x_481_;
v_source_471_ = v_source_478_;
v_target_472_ = v_target_479_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3___redArg(lean_object* v_data_483_){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v_nbuckets_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_484_ = lean_array_get_size(v_data_483_);
v___x_485_ = lean_unsigned_to_nat(2u);
v_nbuckets_486_ = lean_nat_mul(v___x_484_, v___x_485_);
v___x_487_ = lean_unsigned_to_nat(0u);
v___x_488_ = lean_box(0);
v___x_489_ = lean_mk_array(v_nbuckets_486_, v___x_488_);
v___x_490_ = lean_array_propagate_mark(v_data_483_, v___x_489_);
v___x_491_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4___redArg(v___x_487_, v_data_483_, v___x_490_);
return v___x_491_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg(lean_object* v_a_492_, lean_object* v_x_493_){
_start:
{
if (!lean_is_scalar(v_x_493_))
{
lean_object* v_key_495_; lean_object* v_tail_496_; size_t v___x_497_; size_t v___x_498_; uint8_t v___x_499_; 
v_key_495_ = lean_ctor_get(v_x_493_, 0);
v_tail_496_ = lean_ctor_get(v_x_493_, 2);
v___x_497_ = lean_ptr_addr(v_key_495_);
v___x_498_ = lean_ptr_addr(v_a_492_);
v___x_499_ = lean_usize_dec_eq(v___x_497_, v___x_498_);
if (v___x_499_ == 0)
{
v_x_493_ = v_tail_496_;
goto _start;
}
else
{
return v___x_499_;
}
}
else
{
uint8_t v___x_494_; 
v___x_494_ = 0;
return v___x_494_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg___boxed(lean_object* v_a_501_, lean_object* v_x_502_){
_start:
{
uint8_t v_res_503_; lean_object* v_r_504_; 
v_res_503_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg(v_a_501_, v_x_502_);
lean_dec(v_x_502_);
lean_dec_ref(v_a_501_);
v_r_504_ = lean_box(v_res_503_);
return v_r_504_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(lean_object* v_m_505_, lean_object* v_a_506_, lean_object* v_b_507_){
_start:
{
lean_object* v_size_508_; lean_object* v_buckets_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_555_; 
v_size_508_ = lean_ctor_get(v_m_505_, 0);
v_buckets_509_ = lean_ctor_get(v_m_505_, 1);
v_isSharedCheck_555_ = !lean_is_exclusive(v_m_505_);
if (v_isSharedCheck_555_ == 0)
{
v___x_511_ = v_m_505_;
v_isShared_512_ = v_isSharedCheck_555_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_buckets_509_);
lean_inc(v_size_508_);
lean_dec(v_m_505_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_555_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___x_513_; size_t v___x_514_; size_t v___x_515_; size_t v___x_516_; uint64_t v___x_517_; uint64_t v___x_518_; uint64_t v___x_519_; uint64_t v_fold_520_; uint64_t v___x_521_; uint64_t v___x_522_; uint64_t v___x_523_; size_t v___x_524_; size_t v___x_525_; size_t v___x_526_; size_t v___x_527_; size_t v___x_528_; lean_object* v_bkt_529_; uint8_t v___x_530_; 
v___x_513_ = lean_array_get_size(v_buckets_509_);
v___x_514_ = lean_ptr_addr(v_a_506_);
v___x_515_ = ((size_t)3ULL);
v___x_516_ = lean_usize_shift_right(v___x_514_, v___x_515_);
v___x_517_ = lean_usize_to_uint64(v___x_516_);
v___x_518_ = 32ULL;
v___x_519_ = lean_uint64_shift_right(v___x_517_, v___x_518_);
v_fold_520_ = lean_uint64_xor(v___x_517_, v___x_519_);
v___x_521_ = 16ULL;
v___x_522_ = lean_uint64_shift_right(v_fold_520_, v___x_521_);
v___x_523_ = lean_uint64_xor(v_fold_520_, v___x_522_);
v___x_524_ = lean_uint64_to_usize(v___x_523_);
v___x_525_ = lean_usize_of_nat(v___x_513_);
v___x_526_ = ((size_t)1ULL);
v___x_527_ = lean_usize_sub(v___x_525_, v___x_526_);
v___x_528_ = lean_usize_land(v___x_524_, v___x_527_);
v_bkt_529_ = lean_array_uget_borrowed(v_buckets_509_, v___x_528_);
v___x_530_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg(v_a_506_, v_bkt_529_);
if (v___x_530_ == 0)
{
lean_object* v___x_531_; lean_object* v_size_x27_532_; lean_object* v___x_533_; lean_object* v_buckets_x27_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; uint8_t v___x_540_; 
v___x_531_ = lean_unsigned_to_nat(1u);
v_size_x27_532_ = lean_nat_add(v_size_508_, v___x_531_);
lean_dec(v_size_508_);
lean_inc(v_bkt_529_);
v___x_533_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_533_, 0, v_a_506_);
lean_ctor_set(v___x_533_, 1, v_b_507_);
lean_ctor_set(v___x_533_, 2, v_bkt_529_);
v_buckets_x27_534_ = lean_array_uset(v_buckets_509_, v___x_528_, v___x_533_);
v___x_535_ = lean_unsigned_to_nat(4u);
v___x_536_ = lean_nat_mul(v_size_x27_532_, v___x_535_);
v___x_537_ = lean_unsigned_to_nat(3u);
v___x_538_ = lean_nat_div(v___x_536_, v___x_537_);
lean_dec(v___x_536_);
v___x_539_ = lean_array_get_size(v_buckets_x27_534_);
v___x_540_ = lean_nat_dec_le(v___x_538_, v___x_539_);
lean_dec(v___x_538_);
if (v___x_540_ == 0)
{
lean_object* v_val_541_; lean_object* v___x_543_; 
v_val_541_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3___redArg(v_buckets_x27_534_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v_val_541_);
lean_ctor_set(v___x_511_, 0, v_size_x27_532_);
v___x_543_ = v___x_511_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v_size_x27_532_);
lean_ctor_set(v_reuseFailAlloc_544_, 1, v_val_541_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return v___x_543_;
}
}
else
{
lean_object* v___x_546_; 
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v_buckets_x27_534_);
lean_ctor_set(v___x_511_, 0, v_size_x27_532_);
v___x_546_ = v___x_511_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_size_x27_532_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_buckets_x27_534_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
}
else
{
lean_object* v___x_548_; lean_object* v_buckets_x27_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_553_; 
lean_inc(v_bkt_529_);
v___x_548_ = lean_box(0);
v_buckets_x27_549_ = lean_array_uset(v_buckets_509_, v___x_528_, v___x_548_);
v___x_550_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4___redArg(v_a_506_, v_b_507_, v_bkt_529_);
v___x_551_ = lean_array_uset(v_buckets_x27_549_, v___x_528_, v___x_550_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v___x_551_);
v___x_553_ = v___x_511_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v_size_508_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v___x_551_);
v___x_553_ = v_reuseFailAlloc_554_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
return v___x_553_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(lean_object* v_e_556_, lean_object* v_r_557_, lean_object* v_a_558_){
_start:
{
lean_object* v_map_559_; lean_object* v_set_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_584_; 
v_map_559_ = lean_ctor_get(v_a_558_, 0);
v_set_560_ = lean_ctor_get(v_a_558_, 1);
v_isSharedCheck_584_ = !lean_is_exclusive(v_a_558_);
if (v_isSharedCheck_584_ == 0)
{
v___x_562_ = v_a_558_;
v_isShared_563_ = v_isSharedCheck_584_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_set_560_);
lean_inc(v_map_559_);
lean_dec(v_a_558_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_584_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v___x_564_; uint64_t v___x_565_; size_t v___x_566_; lean_object* v___x_567_; size_t v___x_568_; size_t v___x_569_; uint8_t v___x_570_; 
v___x_564_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_565_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_r_557_);
v___x_566_ = lean_uint64_to_usize(v___x_565_);
v___x_567_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_560_, v___x_566_, v_r_557_, v___x_564_);
v___x_568_ = lean_ptr_addr(v___x_567_);
v___x_569_ = lean_ptr_addr(v___x_564_);
v___x_570_ = lean_usize_dec_eq(v___x_568_, v___x_569_);
if (v___x_570_ == 0)
{
lean_object* v___x_571_; lean_object* v___x_573_; 
lean_dec_ref(v_r_557_);
lean_inc_ref(v___x_567_);
v___x_571_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(v_map_559_, v_e_556_, v___x_567_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 0, v___x_571_);
v___x_573_ = v___x_562_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v___x_571_);
lean_ctor_set(v_reuseFailAlloc_575_, 1, v_set_560_);
v___x_573_ = v_reuseFailAlloc_575_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
lean_object* v___x_574_; 
v___x_574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_574_, 0, v___x_567_);
lean_ctor_set(v___x_574_, 1, v___x_573_);
return v___x_574_;
}
}
else
{
lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_581_; 
lean_dec_ref(v___x_567_);
lean_inc_ref_n(v_r_557_, 4);
v___x_576_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(v_map_559_, v_e_556_, v_r_557_);
v___x_577_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(v___x_576_, v_r_557_, v_r_557_);
v___x_578_ = lean_box(0);
v___x_579_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_set_560_, v_r_557_, v___x_578_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 1, v___x_579_);
lean_ctor_set(v___x_562_, 0, v___x_577_);
v___x_581_ = v___x_562_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v___x_579_);
v___x_581_ = v_reuseFailAlloc_583_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
lean_object* v___x_582_; 
v___x_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_582_, 0, v_r_557_);
lean_ctor_set(v___x_582_, 1, v___x_581_);
return v___x_582_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save(lean_object* v_e_585_, lean_object* v_r_586_, lean_object* v_a_587_, lean_object* v_a_588_){
_start:
{
lean_object* v___x_589_; 
v___x_589_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_585_, v_r_586_, v_a_588_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___boxed(lean_object* v_e_590_, lean_object* v_r_591_, lean_object* v_a_592_, lean_object* v_a_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save(v_e_590_, v_r_591_, v_a_592_, v_a_593_);
lean_dec_ref(v_a_592_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0(lean_object* v_00_u03b2_595_, lean_object* v_x_596_, size_t v_x_597_, lean_object* v_x_598_, lean_object* v_x_599_){
_start:
{
lean_object* v___x_600_; 
v___x_600_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_x_596_, v_x_597_, v_x_598_, v_x_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___boxed(lean_object* v_00_u03b2_601_, lean_object* v_x_602_, lean_object* v_x_603_, lean_object* v_x_604_, lean_object* v_x_605_){
_start:
{
size_t v_x_2066__boxed_606_; lean_object* v_res_607_; 
v_x_2066__boxed_606_ = lean_unbox_usize(v_x_603_);
lean_dec(v_x_603_);
v_res_607_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0(v_00_u03b2_601_, v_x_602_, v_x_2066__boxed_606_, v_x_604_, v_x_605_);
lean_dec_ref(v_x_605_);
lean_dec_ref(v_x_604_);
lean_dec_ref(v_x_602_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1(lean_object* v_00_u03b2_608_, lean_object* v_m_609_, lean_object* v_a_610_, lean_object* v_b_611_){
_start:
{
lean_object* v___x_612_; 
v___x_612_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1___redArg(v_m_609_, v_a_610_, v_b_611_);
return v___x_612_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2(lean_object* v_00_u03b2_613_, lean_object* v_x_614_, lean_object* v_x_615_, lean_object* v_x_616_){
_start:
{
lean_object* v___x_617_; 
v___x_617_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_x_614_, v_x_615_, v_x_616_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0(lean_object* v_00_u03b2_618_, lean_object* v_keys_619_, lean_object* v_vals_620_, lean_object* v_heq_621_, lean_object* v_k_622_, lean_object* v_miss_623_, size_t v_i_624_){
_start:
{
lean_object* v___x_625_; 
v___x_625_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___redArg(v_keys_619_, v_k_622_, v_miss_623_, v_i_624_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0___boxed(lean_object* v_00_u03b2_626_, lean_object* v_keys_627_, lean_object* v_vals_628_, lean_object* v_heq_629_, lean_object* v_k_630_, lean_object* v_miss_631_, lean_object* v_i_632_){
_start:
{
size_t v_i_boxed_633_; lean_object* v_res_634_; 
v_i_boxed_633_ = lean_unbox_usize(v_i_632_);
lean_dec(v_i_632_);
v_res_634_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0_spec__0(v_00_u03b2_626_, v_keys_627_, v_vals_628_, v_heq_629_, v_k_630_, v_miss_631_, v_i_boxed_633_);
lean_dec_ref(v_miss_631_);
lean_dec_ref(v_k_630_);
lean_dec_ref(v_vals_628_);
lean_dec_ref(v_keys_627_);
return v_res_634_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2(lean_object* v_00_u03b2_635_, lean_object* v_a_636_, lean_object* v_x_637_){
_start:
{
uint8_t v___x_638_; 
v___x_638_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___redArg(v_a_636_, v_x_637_);
return v___x_638_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2___boxed(lean_object* v_00_u03b2_639_, lean_object* v_a_640_, lean_object* v_x_641_){
_start:
{
uint8_t v_res_642_; lean_object* v_r_643_; 
v_res_642_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__2(v_00_u03b2_639_, v_a_640_, v_x_641_);
lean_dec(v_x_641_);
lean_dec_ref(v_a_640_);
v_r_643_ = lean_box(v_res_642_);
return v_r_643_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3(lean_object* v_00_u03b2_644_, lean_object* v_data_645_){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3___redArg(v_data_645_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4(lean_object* v_00_u03b2_647_, lean_object* v_a_648_, lean_object* v_b_649_, lean_object* v_x_650_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__4___redArg(v_a_648_, v_b_649_, v_x_650_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6(lean_object* v_00_u03b2_652_, lean_object* v_x_653_, size_t v_x_654_, size_t v_x_655_, lean_object* v_x_656_, lean_object* v_x_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___redArg(v_x_653_, v_x_654_, v_x_655_, v_x_656_, v_x_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6___boxed(lean_object* v_00_u03b2_659_, lean_object* v_x_660_, lean_object* v_x_661_, lean_object* v_x_662_, lean_object* v_x_663_, lean_object* v_x_664_){
_start:
{
size_t v_x_2103__boxed_665_; size_t v_x_2104__boxed_666_; lean_object* v_res_667_; 
v_x_2103__boxed_665_ = lean_unbox_usize(v_x_661_);
lean_dec(v_x_661_);
v_x_2104__boxed_666_ = lean_unbox_usize(v_x_662_);
lean_dec(v_x_662_);
v_res_667_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6(v_00_u03b2_659_, v_x_660_, v_x_2103__boxed_665_, v_x_2104__boxed_666_, v_x_663_, v_x_664_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_668_, lean_object* v_i_669_, lean_object* v_source_670_, lean_object* v_target_671_){
_start:
{
lean_object* v___x_672_; 
v___x_672_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4___redArg(v_i_669_, v_source_670_, v_target_671_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8(lean_object* v_00_u03b2_673_, lean_object* v_n_674_, lean_object* v_k_675_, lean_object* v_v_676_){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8___redArg(v_n_674_, v_k_675_, v_v_676_);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9(lean_object* v_00_u03b2_678_, size_t v_depth_679_, lean_object* v_keys_680_, lean_object* v_vals_681_, lean_object* v_heq_682_, lean_object* v_i_683_, lean_object* v_entries_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___redArg(v_depth_679_, v_keys_680_, v_vals_681_, v_i_683_, v_entries_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9___boxed(lean_object* v_00_u03b2_686_, lean_object* v_depth_687_, lean_object* v_keys_688_, lean_object* v_vals_689_, lean_object* v_heq_690_, lean_object* v_i_691_, lean_object* v_entries_692_){
_start:
{
size_t v_depth_boxed_693_; lean_object* v_res_694_; 
v_depth_boxed_693_ = lean_unbox_usize(v_depth_687_);
lean_dec(v_depth_687_);
v_res_694_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__9(v_00_u03b2_686_, v_depth_boxed_693_, v_keys_688_, v_vals_689_, v_heq_690_, v_i_691_, v_entries_692_);
lean_dec_ref(v_vals_689_);
lean_dec_ref(v_keys_688_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_695_, lean_object* v_x_696_, lean_object* v_x_697_){
_start:
{
lean_object* v___x_698_; 
v___x_698_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__1_spec__3_spec__4_spec__6___redArg(v_x_696_, v_x_697_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10(lean_object* v_00_u03b2_699_, lean_object* v_x_700_, lean_object* v_x_701_, lean_object* v_x_702_, lean_object* v_x_703_){
_start:
{
lean_object* v___x_704_; 
v___x_704_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2_spec__6_spec__8_spec__10___redArg(v_x_700_, v_x_701_, v_x_702_, v_x_703_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit(lean_object* v_e_707_, lean_object* v_k_708_, lean_object* v_a_709_, lean_object* v_a_710_){
_start:
{
lean_object* v_map_711_; lean_object* v_set_712_; lean_object* v___f_713_; lean_object* v___f_714_; lean_object* v___x_715_; 
v_map_711_ = lean_ctor_get(v_a_710_, 0);
v_set_712_ = lean_ctor_get(v_a_710_, 1);
v___f_713_ = ((lean_object*)(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__0));
v___f_714_ = ((lean_object*)(l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___closed__1));
lean_inc_ref(v_e_707_);
v___x_715_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_713_, v___f_714_, v_map_711_, v_e_707_);
if (lean_obj_tag(v___x_715_) == 1)
{
lean_object* v_val_716_; lean_object* v___x_717_; 
lean_dec_ref(v_k_708_);
lean_dec_ref(v_e_707_);
v_val_716_ = lean_ctor_get(v___x_715_, 0);
lean_inc(v_val_716_);
lean_dec_ref_known(v___x_715_, 1);
v___x_717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_717_, 0, v_val_716_);
lean_ctor_set(v___x_717_, 1, v_a_710_);
return v___x_717_;
}
else
{
lean_object* v___f_718_; lean_object* v___x_719_; uint64_t v___x_720_; size_t v___x_721_; lean_object* v___x_722_; size_t v___x_723_; size_t v___x_724_; uint8_t v___x_725_; 
lean_dec(v___x_715_);
v___f_718_ = ((lean_object*)(l_Lean_Meta_Sym_instBEqAlphaKey___closed__0));
v___x_719_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_720_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_707_);
v___x_721_ = lean_uint64_to_usize(v___x_720_);
lean_inc_ref(v_e_707_);
lean_inc_ref(v_set_712_);
v___x_722_ = l_Lean_PersistentHashMap_findKeyDAux___redArg(v___f_718_, v_set_712_, v___x_721_, v_e_707_, v___x_719_);
v___x_723_ = lean_ptr_addr(v___x_722_);
v___x_724_ = lean_ptr_addr(v___x_719_);
v___x_725_ = lean_usize_dec_eq(v___x_723_, v___x_724_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; 
lean_dec_ref(v_k_708_);
lean_dec_ref(v_e_707_);
v___x_726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_722_);
lean_ctor_set(v___x_726_, 1, v_a_710_);
return v___x_726_;
}
else
{
lean_object* v___x_727_; 
lean_dec(v___x_722_);
lean_inc_ref(v_a_709_);
v___x_727_ = lean_apply_2(v_k_708_, v_a_709_, v_a_710_);
if (lean_ptr_tag(v___x_727_) == 0)
{
lean_object* v_a_728_; lean_object* v_a_729_; lean_object* v___x_730_; 
v_a_728_ = lean_ctor_get(v___x_727_, 0);
lean_inc(v_a_728_);
v_a_729_ = lean_ctor_get(v___x_727_, 1);
lean_inc(v_a_729_);
lean_dec_ref_known(v___x_727_, 2);
v___x_730_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_707_, v_a_728_, v_a_729_);
return v___x_730_;
}
else
{
lean_dec_ref(v_e_707_);
return v___x_727_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit___boxed(lean_object* v_e_731_, lean_object* v_k_732_, lean_object* v_a_733_, lean_object* v_a_734_){
_start:
{
lean_object* v_res_735_; 
v_res_735_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visit(v_e_731_, v_k_732_, v_a_733_, v_a_734_);
lean_dec_ref(v_a_733_);
return v_res_735_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg(lean_object* v_a_736_, lean_object* v_x_737_){
_start:
{
if (!lean_is_scalar(v_x_737_))
{
lean_object* v_key_739_; lean_object* v_value_740_; lean_object* v_tail_741_; size_t v___x_742_; size_t v___x_743_; uint8_t v___x_744_; 
v_key_739_ = lean_ctor_get(v_x_737_, 0);
v_value_740_ = lean_ctor_get(v_x_737_, 1);
v_tail_741_ = lean_ctor_get(v_x_737_, 2);
v___x_742_ = lean_ptr_addr(v_key_739_);
v___x_743_ = lean_ptr_addr(v_a_736_);
v___x_744_ = lean_usize_dec_eq(v___x_742_, v___x_743_);
if (v___x_744_ == 0)
{
v_x_737_ = v_tail_741_;
goto _start;
}
else
{
lean_object* v___x_746_; 
lean_inc(v_value_740_);
v___x_746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_746_, 0, v_value_740_);
return v___x_746_;
}
}
else
{
lean_object* v___x_738_; 
v___x_738_ = lean_box(0);
return v___x_738_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg___boxed(lean_object* v_a_747_, lean_object* v_x_748_){
_start:
{
lean_object* v_res_749_; 
v_res_749_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg(v_a_747_, v_x_748_);
lean_dec(v_x_748_);
lean_dec_ref(v_a_747_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(lean_object* v_m_750_, lean_object* v_a_751_){
_start:
{
lean_object* v_buckets_752_; lean_object* v___x_753_; size_t v___x_754_; size_t v___x_755_; size_t v___x_756_; uint64_t v___x_757_; uint64_t v___x_758_; uint64_t v___x_759_; uint64_t v_fold_760_; uint64_t v___x_761_; uint64_t v___x_762_; uint64_t v___x_763_; size_t v___x_764_; size_t v___x_765_; size_t v___x_766_; size_t v___x_767_; size_t v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v_buckets_752_ = lean_ctor_get(v_m_750_, 1);
v___x_753_ = lean_array_get_size(v_buckets_752_);
v___x_754_ = lean_ptr_addr(v_a_751_);
v___x_755_ = ((size_t)3ULL);
v___x_756_ = lean_usize_shift_right(v___x_754_, v___x_755_);
v___x_757_ = lean_usize_to_uint64(v___x_756_);
v___x_758_ = 32ULL;
v___x_759_ = lean_uint64_shift_right(v___x_757_, v___x_758_);
v_fold_760_ = lean_uint64_xor(v___x_757_, v___x_759_);
v___x_761_ = 16ULL;
v___x_762_ = lean_uint64_shift_right(v_fold_760_, v___x_761_);
v___x_763_ = lean_uint64_xor(v_fold_760_, v___x_762_);
v___x_764_ = lean_uint64_to_usize(v___x_763_);
v___x_765_ = lean_usize_of_nat(v___x_753_);
v___x_766_ = ((size_t)1ULL);
v___x_767_ = lean_usize_sub(v___x_765_, v___x_766_);
v___x_768_ = lean_usize_land(v___x_764_, v___x_767_);
v___x_769_ = lean_array_uget_borrowed(v_buckets_752_, v___x_768_);
v___x_770_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg(v_a_751_, v___x_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg___boxed(lean_object* v_m_771_, lean_object* v_a_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_m_771_, v_a_772_);
lean_dec_ref(v_a_772_);
lean_dec_ref(v_m_771_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_774_, lean_object* v_vals_775_, lean_object* v_k_776_, lean_object* v_miss_777_, size_t v_i_778_){
_start:
{
size_t v___x_779_; uint8_t v___x_780_; 
v___x_779_ = lean_array_size(v_keys_774_);
v___x_780_ = lean_usize_dec_lt(v_i_778_, v___x_779_);
if (v___x_780_ == 0)
{
lean_inc(v_miss_777_);
return v_miss_777_;
}
else
{
lean_object* v_key_781_; uint8_t v___x_782_; 
v_key_781_ = lean_array_uget_borrowed(v_keys_774_, v_i_778_);
v___x_782_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_k_776_, v_key_781_);
if (v___x_782_ == 0)
{
size_t v___x_783_; size_t v___x_784_; 
v___x_783_ = ((size_t)1ULL);
v___x_784_ = lean_usize_add(v_i_778_, v___x_783_);
v_i_778_ = v___x_784_;
goto _start;
}
else
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_786_ = lean_array_uget_borrowed(v_vals_775_, v_i_778_);
lean_inc(v___x_786_);
lean_inc(v_key_781_);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v_key_781_);
lean_ctor_set(v___x_787_, 1, v___x_786_);
v___x_788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_788_, 0, v___x_787_);
return v___x_788_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_789_, lean_object* v_vals_790_, lean_object* v_k_791_, lean_object* v_miss_792_, lean_object* v_i_793_){
_start:
{
size_t v_i_boxed_794_; lean_object* v_res_795_; 
v_i_boxed_794_ = lean_unbox_usize(v_i_793_);
lean_dec(v_i_793_);
v_res_795_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(v_keys_789_, v_vals_790_, v_k_791_, v_miss_792_, v_i_boxed_794_);
lean_dec(v_miss_792_);
lean_dec_ref(v_k_791_);
lean_dec_ref(v_vals_790_);
lean_dec_ref(v_keys_789_);
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg(lean_object* v_x_796_, size_t v_x_797_, lean_object* v_x_798_){
_start:
{
if (lean_ptr_tag(v_x_796_) == 0)
{
lean_object* v_es_799_; lean_object* v___x_800_; size_t v___x_801_; size_t v___x_802_; lean_object* v_j_803_; lean_object* v___x_804_; 
v_es_799_ = lean_ctor_get(v_x_796_, 0);
v___x_800_ = lean_box(2);
v___x_801_ = ((size_t)31ULL);
v___x_802_ = lean_usize_land(v_x_797_, v___x_801_);
v_j_803_ = lean_usize_to_nat(v___x_802_);
v___x_804_ = lean_array_get_borrowed(v___x_800_, v_es_799_, v_j_803_);
lean_dec(v_j_803_);
switch(lean_obj_tag(v___x_804_))
{
case 0:
{
lean_object* v_key_805_; lean_object* v_val_806_; uint8_t v___x_807_; 
v_key_805_ = lean_ctor_get(v___x_804_, 0);
v_val_806_ = lean_ctor_get(v___x_804_, 1);
v___x_807_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaEq(v_x_798_, v_key_805_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; 
v___x_808_ = lean_box(0);
return v___x_808_;
}
else
{
lean_object* v___x_809_; lean_object* v___x_810_; 
lean_inc(v_val_806_);
lean_inc(v_key_805_);
v___x_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_809_, 0, v_key_805_);
lean_ctor_set(v___x_809_, 1, v_val_806_);
v___x_810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
return v___x_810_;
}
}
case 1:
{
lean_object* v_node_811_; size_t v___x_812_; size_t v___x_813_; 
v_node_811_ = lean_ctor_get(v___x_804_, 0);
v___x_812_ = ((size_t)5ULL);
v___x_813_ = lean_usize_shift_right(v_x_797_, v___x_812_);
v_x_796_ = v_node_811_;
v_x_797_ = v___x_813_;
goto _start;
}
case 2:
{
lean_object* v___x_815_; 
v___x_815_ = lean_box(0);
return v___x_815_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_816_; lean_object* v_vs_817_; lean_object* v___x_818_; size_t v_i_819_; lean_object* v___x_820_; 
v_ks_816_ = lean_ctor_get(v_x_796_, 0);
v_vs_817_ = lean_ctor_get(v_x_796_, 1);
v___x_818_ = lean_box(0);
v_i_819_ = ((size_t)0ULL);
v___x_820_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(v_ks_816_, v_vs_817_, v_x_798_, v___x_818_, v_i_819_);
return v___x_820_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg___boxed(lean_object* v_x_821_, lean_object* v_x_822_, lean_object* v_x_823_){
_start:
{
size_t v_x_7151__boxed_824_; lean_object* v_res_825_; 
v_x_7151__boxed_824_ = lean_unbox_usize(v_x_822_);
lean_dec(v_x_822_);
v_res_825_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg(v_x_821_, v_x_7151__boxed_824_, v_x_823_);
lean_dec_ref(v_x_823_);
lean_dec_ref(v_x_821_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(lean_object* v_x_826_, lean_object* v_x_827_){
_start:
{
uint64_t v___x_828_; size_t v___x_829_; lean_object* v___x_830_; 
v___x_828_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_x_827_);
v___x_829_ = lean_uint64_to_usize(v___x_828_);
v___x_830_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg(v_x_826_, v___x_829_, v_x_827_);
return v___x_830_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg___boxed(lean_object* v_x_831_, lean_object* v_x_832_){
_start:
{
lean_object* v_res_833_; 
v_res_833_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(v_x_831_, v_x_832_);
lean_dec_ref(v_x_832_);
lean_dec_ref(v_x_831_);
return v_res_833_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(lean_object* v_e_834_, lean_object* v_a_835_, lean_object* v_a_836_){
_start:
{
switch(lean_ptr_tag(v_e_834_))
{
case 4:
{
lean_object* v_declName_837_; lean_object* v_map_838_; lean_object* v_set_839_; lean_object* v___x_840_; 
v_declName_837_ = lean_ctor_get(v_e_834_, 0);
v_map_838_ = lean_ctor_get(v_a_836_, 0);
v_set_839_ = lean_ctor_get(v_a_836_, 1);
v___x_840_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(v_set_839_, v_e_834_);
if (!lean_is_scalar(v___x_840_))
{
lean_object* v_val_856_; lean_object* v_fst_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_864_; 
lean_dec_ref_known(v_e_834_, 2);
v_val_856_ = lean_ctor_get(v___x_840_, 0);
lean_inc(v_val_856_);
lean_dec_ref_known(v___x_840_, 1);
v_fst_857_ = lean_ctor_get(v_val_856_, 0);
v_isSharedCheck_864_ = !lean_is_exclusive(v_val_856_);
if (v_isSharedCheck_864_ == 0)
{
lean_object* v_unused_865_; 
v_unused_865_ = lean_ctor_get(v_val_856_, 1);
lean_dec(v_unused_865_);
v___x_859_ = v_val_856_;
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_fst_857_);
lean_dec(v_val_856_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_864_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
lean_object* v___x_862_; 
if (v_isShared_860_ == 0)
{
lean_ctor_set(v___x_859_, 1, v_a_836_);
v___x_862_ = v___x_859_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_fst_857_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v_a_836_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
}
else
{
uint8_t v___x_841_; 
lean_inc(v_declName_837_);
v___x_841_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_isReducible(v_a_835_, v_declName_837_);
if (v___x_841_ == 0)
{
lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_851_; 
lean_inc_ref(v_set_839_);
lean_inc_ref(v_map_838_);
v_isSharedCheck_851_ = !lean_is_exclusive(v_a_836_);
if (v_isSharedCheck_851_ == 0)
{
lean_object* v_unused_852_; lean_object* v_unused_853_; 
v_unused_852_ = lean_ctor_get(v_a_836_, 1);
lean_dec(v_unused_852_);
v_unused_853_ = lean_ctor_get(v_a_836_, 0);
lean_dec(v_unused_853_);
v___x_843_ = v_a_836_;
v_isShared_844_ = v_isSharedCheck_851_;
goto v_resetjp_842_;
}
else
{
lean_dec(v_a_836_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_851_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_848_; 
v___x_845_ = lean_box(0);
lean_inc_ref(v_e_834_);
v___x_846_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_set_839_, v_e_834_, v___x_845_);
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 1, v___x_846_);
v___x_848_ = v___x_843_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v_map_838_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v___x_846_);
v___x_848_ = v_reuseFailAlloc_850_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
lean_object* v___x_849_; 
v___x_849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_849_, 0, v_e_834_);
lean_ctor_set(v___x_849_, 1, v___x_848_);
return v___x_849_;
}
}
}
else
{
lean_object* v___x_854_; lean_object* v___x_855_; 
lean_dec_ref_known(v_e_834_, 2);
v___x_854_ = lean_box(0);
v___x_855_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_855_, 0, v___x_854_);
lean_ctor_set(v___x_855_, 1, v_a_836_);
return v___x_855_;
}
}
}
case 5:
{
lean_object* v_fn_866_; lean_object* v_arg_867_; lean_object* v_map_868_; lean_object* v_set_869_; lean_object* v___x_870_; 
v_fn_866_ = lean_ctor_get(v_e_834_, 0);
v_arg_867_ = lean_ctor_get(v_e_834_, 1);
v_map_868_ = lean_ctor_get(v_a_836_, 0);
v_set_869_ = lean_ctor_get(v_a_836_, 1);
v___x_870_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_868_, v_e_834_);
if (lean_obj_tag(v___x_870_) == 1)
{
lean_object* v_val_871_; lean_object* v___x_872_; 
lean_dec_ref_known(v_e_834_, 2);
v_val_871_ = lean_ctor_get(v___x_870_, 0);
lean_inc(v_val_871_);
lean_dec_ref_known(v___x_870_, 1);
v___x_872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_872_, 0, v_val_871_);
lean_ctor_set(v___x_872_, 1, v_a_836_);
return v___x_872_;
}
else
{
lean_object* v___x_873_; uint64_t v___x_874_; size_t v___x_875_; lean_object* v___x_876_; size_t v___x_877_; size_t v___x_878_; uint8_t v___x_879_; 
lean_dec(v___x_870_);
v___x_873_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_874_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_834_);
v___x_875_ = lean_uint64_to_usize(v___x_874_);
v___x_876_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_869_, v___x_875_, v_e_834_, v___x_873_);
v___x_877_ = lean_ptr_addr(v___x_876_);
v___x_878_ = lean_ptr_addr(v___x_873_);
v___x_879_ = lean_usize_dec_eq(v___x_877_, v___x_878_);
if (v___x_879_ == 0)
{
lean_object* v___x_880_; 
lean_dec_ref_known(v_e_834_, 2);
v___x_880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_876_);
lean_ctor_set(v___x_880_, 1, v_a_836_);
return v___x_880_;
}
else
{
lean_object* v___x_881_; 
lean_dec_ref(v___x_876_);
lean_inc_ref(v_fn_866_);
v___x_881_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_fn_866_, v_a_835_, v_a_836_);
if (lean_ptr_tag(v___x_881_) == 0)
{
lean_object* v_a_882_; lean_object* v_a_883_; lean_object* v___x_884_; 
v_a_882_ = lean_ctor_get(v___x_881_, 0);
lean_inc(v_a_882_);
v_a_883_ = lean_ctor_get(v___x_881_, 1);
lean_inc(v_a_883_);
lean_dec_ref_known(v___x_881_, 2);
lean_inc_ref(v_arg_867_);
v___x_884_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_arg_867_, v_a_835_, v_a_883_);
if (lean_ptr_tag(v___x_884_) == 0)
{
lean_object* v_a_885_; lean_object* v_a_886_; size_t v___x_887_; size_t v___x_888_; uint8_t v___x_889_; 
v_a_885_ = lean_ctor_get(v___x_884_, 0);
lean_inc(v_a_885_);
v_a_886_ = lean_ctor_get(v___x_884_, 1);
lean_inc(v_a_886_);
lean_dec_ref_known(v___x_884_, 2);
v___x_887_ = lean_ptr_addr(v_fn_866_);
v___x_888_ = lean_ptr_addr(v_a_882_);
v___x_889_ = lean_usize_dec_eq(v___x_887_, v___x_888_);
if (v___x_889_ == 0)
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = l_Lean_Expr_app___override(v_a_882_, v_a_885_);
v___x_891_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_890_, v_a_886_);
return v___x_891_;
}
else
{
size_t v___x_892_; size_t v___x_893_; uint8_t v___x_894_; 
v___x_892_ = lean_ptr_addr(v_arg_867_);
v___x_893_ = lean_ptr_addr(v_a_885_);
v___x_894_ = lean_usize_dec_eq(v___x_892_, v___x_893_);
if (v___x_894_ == 0)
{
lean_object* v___x_895_; lean_object* v___x_896_; 
v___x_895_ = l_Lean_Expr_app___override(v_a_882_, v_a_885_);
v___x_896_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_895_, v_a_886_);
return v___x_896_;
}
else
{
lean_object* v___x_897_; 
lean_dec(v_a_885_);
lean_dec(v_a_882_);
lean_inc_ref(v_e_834_);
v___x_897_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v_e_834_, v_a_886_);
return v___x_897_;
}
}
}
else
{
lean_dec(v_a_882_);
lean_dec_ref_known(v_e_834_, 2);
return v___x_884_;
}
}
else
{
lean_dec_ref_known(v_e_834_, 2);
return v___x_881_;
}
}
}
}
case 6:
{
lean_object* v_binderName_898_; lean_object* v_binderType_899_; lean_object* v_body_900_; uint8_t v_binderInfo_901_; lean_object* v_map_902_; lean_object* v_set_903_; lean_object* v___x_904_; 
v_binderName_898_ = lean_ctor_get(v_e_834_, 0);
v_binderType_899_ = lean_ctor_get(v_e_834_, 1);
v_body_900_ = lean_ctor_get(v_e_834_, 2);
v_binderInfo_901_ = lean_ctor_get_uint8(v_e_834_, sizeof(void*)*3 + 8);
v_map_902_ = lean_ctor_get(v_a_836_, 0);
v_set_903_ = lean_ctor_get(v_a_836_, 1);
v___x_904_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_902_, v_e_834_);
if (lean_obj_tag(v___x_904_) == 1)
{
lean_object* v_val_905_; lean_object* v___x_906_; 
lean_dec_ref_known(v_e_834_, 3);
v_val_905_ = lean_ctor_get(v___x_904_, 0);
lean_inc(v_val_905_);
lean_dec_ref_known(v___x_904_, 1);
v___x_906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_906_, 0, v_val_905_);
lean_ctor_set(v___x_906_, 1, v_a_836_);
return v___x_906_;
}
else
{
lean_object* v___x_907_; uint64_t v___x_908_; size_t v___x_909_; lean_object* v___x_910_; size_t v___x_911_; size_t v___x_912_; uint8_t v___x_913_; 
lean_dec(v___x_904_);
v___x_907_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_908_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_834_);
v___x_909_ = lean_uint64_to_usize(v___x_908_);
v___x_910_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_903_, v___x_909_, v_e_834_, v___x_907_);
v___x_911_ = lean_ptr_addr(v___x_910_);
v___x_912_ = lean_ptr_addr(v___x_907_);
v___x_913_ = lean_usize_dec_eq(v___x_911_, v___x_912_);
if (v___x_913_ == 0)
{
lean_object* v___x_914_; 
lean_dec_ref_known(v_e_834_, 3);
v___x_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_910_);
lean_ctor_set(v___x_914_, 1, v_a_836_);
return v___x_914_;
}
else
{
lean_object* v___x_915_; 
lean_dec_ref(v___x_910_);
lean_inc_ref(v_binderType_899_);
v___x_915_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_binderType_899_, v_a_835_, v_a_836_);
if (lean_ptr_tag(v___x_915_) == 0)
{
lean_object* v_a_916_; lean_object* v_a_917_; lean_object* v___x_918_; 
v_a_916_ = lean_ctor_get(v___x_915_, 0);
lean_inc(v_a_916_);
v_a_917_ = lean_ctor_get(v___x_915_, 1);
lean_inc(v_a_917_);
lean_dec_ref_known(v___x_915_, 2);
lean_inc_ref(v_body_900_);
v___x_918_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_body_900_, v_a_835_, v_a_917_);
if (lean_ptr_tag(v___x_918_) == 0)
{
lean_object* v_a_919_; lean_object* v_a_920_; size_t v___x_921_; size_t v___x_922_; uint8_t v___x_923_; 
v_a_919_ = lean_ctor_get(v___x_918_, 0);
lean_inc(v_a_919_);
v_a_920_ = lean_ctor_get(v___x_918_, 1);
lean_inc(v_a_920_);
lean_dec_ref_known(v___x_918_, 2);
v___x_921_ = lean_ptr_addr(v_binderType_899_);
v___x_922_ = lean_ptr_addr(v_a_916_);
v___x_923_ = lean_usize_dec_eq(v___x_921_, v___x_922_);
if (v___x_923_ == 0)
{
lean_object* v___x_924_; lean_object* v___x_925_; 
lean_inc(v_binderName_898_);
v___x_924_ = l_Lean_Expr_lam___override(v_binderName_898_, v_a_916_, v_a_919_, v_binderInfo_901_);
v___x_925_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_924_, v_a_920_);
return v___x_925_;
}
else
{
size_t v___x_926_; size_t v___x_927_; uint8_t v___x_928_; 
v___x_926_ = lean_ptr_addr(v_body_900_);
v___x_927_ = lean_ptr_addr(v_a_919_);
v___x_928_ = lean_usize_dec_eq(v___x_926_, v___x_927_);
if (v___x_928_ == 0)
{
lean_object* v___x_929_; lean_object* v___x_930_; 
lean_inc(v_binderName_898_);
v___x_929_ = l_Lean_Expr_lam___override(v_binderName_898_, v_a_916_, v_a_919_, v_binderInfo_901_);
v___x_930_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_929_, v_a_920_);
return v___x_930_;
}
else
{
uint8_t v___x_931_; 
v___x_931_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_901_, v_binderInfo_901_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___x_933_; 
lean_inc(v_binderName_898_);
v___x_932_ = l_Lean_Expr_lam___override(v_binderName_898_, v_a_916_, v_a_919_, v_binderInfo_901_);
v___x_933_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_932_, v_a_920_);
return v___x_933_;
}
else
{
lean_object* v___x_934_; 
lean_dec(v_a_919_);
lean_dec(v_a_916_);
lean_inc_ref(v_e_834_);
v___x_934_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v_e_834_, v_a_920_);
return v___x_934_;
}
}
}
}
else
{
lean_dec(v_a_916_);
lean_dec_ref_known(v_e_834_, 3);
return v___x_918_;
}
}
else
{
lean_dec_ref_known(v_e_834_, 3);
return v___x_915_;
}
}
}
}
case 7:
{
lean_object* v_binderName_935_; lean_object* v_binderType_936_; lean_object* v_body_937_; uint8_t v_binderInfo_938_; lean_object* v_map_939_; lean_object* v_set_940_; lean_object* v___x_941_; 
v_binderName_935_ = lean_ctor_get(v_e_834_, 0);
v_binderType_936_ = lean_ctor_get(v_e_834_, 1);
v_body_937_ = lean_ctor_get(v_e_834_, 2);
v_binderInfo_938_ = lean_ctor_get_uint8(v_e_834_, sizeof(void*)*3 + 8);
v_map_939_ = lean_ctor_get(v_a_836_, 0);
v_set_940_ = lean_ctor_get(v_a_836_, 1);
v___x_941_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_939_, v_e_834_);
if (lean_obj_tag(v___x_941_) == 1)
{
lean_object* v_val_942_; lean_object* v___x_943_; 
lean_dec_ref_known(v_e_834_, 3);
v_val_942_ = lean_ctor_get(v___x_941_, 0);
lean_inc(v_val_942_);
lean_dec_ref_known(v___x_941_, 1);
v___x_943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_943_, 0, v_val_942_);
lean_ctor_set(v___x_943_, 1, v_a_836_);
return v___x_943_;
}
else
{
lean_object* v___x_944_; uint64_t v___x_945_; size_t v___x_946_; lean_object* v___x_947_; size_t v___x_948_; size_t v___x_949_; uint8_t v___x_950_; 
lean_dec(v___x_941_);
v___x_944_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_945_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_834_);
v___x_946_ = lean_uint64_to_usize(v___x_945_);
v___x_947_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_940_, v___x_946_, v_e_834_, v___x_944_);
v___x_948_ = lean_ptr_addr(v___x_947_);
v___x_949_ = lean_ptr_addr(v___x_944_);
v___x_950_ = lean_usize_dec_eq(v___x_948_, v___x_949_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; 
lean_dec_ref_known(v_e_834_, 3);
v___x_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_951_, 0, v___x_947_);
lean_ctor_set(v___x_951_, 1, v_a_836_);
return v___x_951_;
}
else
{
lean_object* v___x_952_; 
lean_dec_ref(v___x_947_);
lean_inc_ref(v_binderType_936_);
v___x_952_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_binderType_936_, v_a_835_, v_a_836_);
if (lean_ptr_tag(v___x_952_) == 0)
{
lean_object* v_a_953_; lean_object* v_a_954_; lean_object* v___x_955_; 
v_a_953_ = lean_ctor_get(v___x_952_, 0);
lean_inc(v_a_953_);
v_a_954_ = lean_ctor_get(v___x_952_, 1);
lean_inc(v_a_954_);
lean_dec_ref_known(v___x_952_, 2);
lean_inc_ref(v_body_937_);
v___x_955_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_body_937_, v_a_835_, v_a_954_);
if (lean_ptr_tag(v___x_955_) == 0)
{
lean_object* v_a_956_; lean_object* v_a_957_; size_t v___x_958_; size_t v___x_959_; uint8_t v___x_960_; 
v_a_956_ = lean_ctor_get(v___x_955_, 0);
lean_inc(v_a_956_);
v_a_957_ = lean_ctor_get(v___x_955_, 1);
lean_inc(v_a_957_);
lean_dec_ref_known(v___x_955_, 2);
v___x_958_ = lean_ptr_addr(v_binderType_936_);
v___x_959_ = lean_ptr_addr(v_a_953_);
v___x_960_ = lean_usize_dec_eq(v___x_958_, v___x_959_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; lean_object* v___x_962_; 
lean_inc(v_binderName_935_);
v___x_961_ = l_Lean_Expr_forallE___override(v_binderName_935_, v_a_953_, v_a_956_, v_binderInfo_938_);
v___x_962_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_961_, v_a_957_);
return v___x_962_;
}
else
{
size_t v___x_963_; size_t v___x_964_; uint8_t v___x_965_; 
v___x_963_ = lean_ptr_addr(v_body_937_);
v___x_964_ = lean_ptr_addr(v_a_956_);
v___x_965_ = lean_usize_dec_eq(v___x_963_, v___x_964_);
if (v___x_965_ == 0)
{
lean_object* v___x_966_; lean_object* v___x_967_; 
lean_inc(v_binderName_935_);
v___x_966_ = l_Lean_Expr_forallE___override(v_binderName_935_, v_a_953_, v_a_956_, v_binderInfo_938_);
v___x_967_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_966_, v_a_957_);
return v___x_967_;
}
else
{
uint8_t v___x_968_; 
v___x_968_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_938_, v_binderInfo_938_);
if (v___x_968_ == 0)
{
lean_object* v___x_969_; lean_object* v___x_970_; 
lean_inc(v_binderName_935_);
v___x_969_ = l_Lean_Expr_forallE___override(v_binderName_935_, v_a_953_, v_a_956_, v_binderInfo_938_);
v___x_970_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_969_, v_a_957_);
return v___x_970_;
}
else
{
lean_object* v___x_971_; 
lean_dec(v_a_956_);
lean_dec(v_a_953_);
lean_inc_ref(v_e_834_);
v___x_971_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v_e_834_, v_a_957_);
return v___x_971_;
}
}
}
}
else
{
lean_dec(v_a_953_);
lean_dec_ref_known(v_e_834_, 3);
return v___x_955_;
}
}
else
{
lean_dec_ref_known(v_e_834_, 3);
return v___x_952_;
}
}
}
}
case 8:
{
lean_object* v_declName_972_; lean_object* v_type_973_; lean_object* v_value_974_; lean_object* v_body_975_; uint8_t v_nondep_976_; lean_object* v_map_977_; lean_object* v_set_978_; lean_object* v___x_979_; 
v_declName_972_ = lean_ctor_get(v_e_834_, 0);
v_type_973_ = lean_ctor_get(v_e_834_, 1);
v_value_974_ = lean_ctor_get(v_e_834_, 2);
v_body_975_ = lean_ctor_get(v_e_834_, 3);
v_nondep_976_ = lean_ctor_get_uint8(v_e_834_, sizeof(void*)*4 + 8);
v_map_977_ = lean_ctor_get(v_a_836_, 0);
v_set_978_ = lean_ctor_get(v_a_836_, 1);
v___x_979_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_977_, v_e_834_);
if (lean_obj_tag(v___x_979_) == 1)
{
lean_object* v_val_980_; lean_object* v___x_981_; 
lean_dec_ref_known(v_e_834_, 4);
v_val_980_ = lean_ctor_get(v___x_979_, 0);
lean_inc(v_val_980_);
lean_dec_ref_known(v___x_979_, 1);
v___x_981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_981_, 0, v_val_980_);
lean_ctor_set(v___x_981_, 1, v_a_836_);
return v___x_981_;
}
else
{
lean_object* v___x_982_; uint64_t v___x_983_; size_t v___x_984_; lean_object* v___x_985_; size_t v___x_986_; size_t v___x_987_; uint8_t v___x_988_; 
lean_dec(v___x_979_);
v___x_982_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_983_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_834_);
v___x_984_ = lean_uint64_to_usize(v___x_983_);
v___x_985_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_978_, v___x_984_, v_e_834_, v___x_982_);
v___x_986_ = lean_ptr_addr(v___x_985_);
v___x_987_ = lean_ptr_addr(v___x_982_);
v___x_988_ = lean_usize_dec_eq(v___x_986_, v___x_987_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; 
lean_dec_ref_known(v_e_834_, 4);
v___x_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_989_, 0, v___x_985_);
lean_ctor_set(v___x_989_, 1, v_a_836_);
return v___x_989_;
}
else
{
lean_object* v___x_990_; 
lean_dec_ref(v___x_985_);
lean_inc_ref(v_type_973_);
v___x_990_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_type_973_, v_a_835_, v_a_836_);
if (lean_ptr_tag(v___x_990_) == 0)
{
lean_object* v_a_991_; lean_object* v_a_992_; lean_object* v___x_993_; 
v_a_991_ = lean_ctor_get(v___x_990_, 0);
lean_inc(v_a_991_);
v_a_992_ = lean_ctor_get(v___x_990_, 1);
lean_inc(v_a_992_);
lean_dec_ref_known(v___x_990_, 2);
lean_inc_ref(v_value_974_);
v___x_993_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_value_974_, v_a_835_, v_a_992_);
if (lean_ptr_tag(v___x_993_) == 0)
{
lean_object* v_a_994_; lean_object* v_a_995_; lean_object* v___x_996_; 
v_a_994_ = lean_ctor_get(v___x_993_, 0);
lean_inc(v_a_994_);
v_a_995_ = lean_ctor_get(v___x_993_, 1);
lean_inc(v_a_995_);
lean_dec_ref_known(v___x_993_, 2);
lean_inc_ref(v_body_975_);
v___x_996_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_body_975_, v_a_835_, v_a_995_);
if (lean_ptr_tag(v___x_996_) == 0)
{
lean_object* v_a_997_; lean_object* v_a_998_; size_t v___x_999_; size_t v___x_1000_; uint8_t v___x_1001_; 
v_a_997_ = lean_ctor_get(v___x_996_, 0);
lean_inc(v_a_997_);
v_a_998_ = lean_ctor_get(v___x_996_, 1);
lean_inc(v_a_998_);
lean_dec_ref_known(v___x_996_, 2);
v___x_999_ = lean_ptr_addr(v_type_973_);
v___x_1000_ = lean_ptr_addr(v_a_991_);
v___x_1001_ = lean_usize_dec_eq(v___x_999_, v___x_1000_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
lean_inc(v_declName_972_);
v___x_1002_ = l_Lean_Expr_letE___override(v_declName_972_, v_a_991_, v_a_994_, v_a_997_, v_nondep_976_);
v___x_1003_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_1002_, v_a_998_);
return v___x_1003_;
}
else
{
size_t v___x_1004_; size_t v___x_1005_; uint8_t v___x_1006_; 
v___x_1004_ = lean_ptr_addr(v_value_974_);
v___x_1005_ = lean_ptr_addr(v_a_994_);
v___x_1006_ = lean_usize_dec_eq(v___x_1004_, v___x_1005_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
lean_inc(v_declName_972_);
v___x_1007_ = l_Lean_Expr_letE___override(v_declName_972_, v_a_991_, v_a_994_, v_a_997_, v_nondep_976_);
v___x_1008_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_1007_, v_a_998_);
return v___x_1008_;
}
else
{
size_t v___x_1009_; size_t v___x_1010_; uint8_t v___x_1011_; 
v___x_1009_ = lean_ptr_addr(v_body_975_);
v___x_1010_ = lean_ptr_addr(v_a_997_);
v___x_1011_ = lean_usize_dec_eq(v___x_1009_, v___x_1010_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
lean_inc(v_declName_972_);
v___x_1012_ = l_Lean_Expr_letE___override(v_declName_972_, v_a_991_, v_a_994_, v_a_997_, v_nondep_976_);
v___x_1013_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_1012_, v_a_998_);
return v___x_1013_;
}
else
{
lean_object* v___x_1014_; 
lean_dec(v_a_997_);
lean_dec(v_a_994_);
lean_dec(v_a_991_);
lean_inc_ref(v_e_834_);
v___x_1014_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v_e_834_, v_a_998_);
return v___x_1014_;
}
}
}
}
else
{
lean_dec(v_a_994_);
lean_dec(v_a_991_);
lean_dec_ref_known(v_e_834_, 4);
return v___x_996_;
}
}
else
{
lean_dec(v_a_991_);
lean_dec_ref_known(v_e_834_, 4);
return v___x_993_;
}
}
else
{
lean_dec_ref_known(v_e_834_, 4);
return v___x_990_;
}
}
}
}
case 10:
{
lean_object* v_data_1015_; lean_object* v_expr_1016_; lean_object* v_map_1017_; lean_object* v_set_1018_; lean_object* v___x_1019_; 
v_data_1015_ = lean_ctor_get(v_e_834_, 0);
v_expr_1016_ = lean_ctor_get(v_e_834_, 1);
v_map_1017_ = lean_ctor_get(v_a_836_, 0);
v_set_1018_ = lean_ctor_get(v_a_836_, 1);
v___x_1019_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_1017_, v_e_834_);
if (lean_obj_tag(v___x_1019_) == 1)
{
lean_object* v_val_1020_; lean_object* v___x_1021_; 
lean_dec_ref_known(v_e_834_, 2);
v_val_1020_ = lean_ctor_get(v___x_1019_, 0);
lean_inc(v_val_1020_);
lean_dec_ref_known(v___x_1019_, 1);
v___x_1021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1021_, 0, v_val_1020_);
lean_ctor_set(v___x_1021_, 1, v_a_836_);
return v___x_1021_;
}
else
{
lean_object* v___x_1022_; uint64_t v___x_1023_; size_t v___x_1024_; lean_object* v___x_1025_; size_t v___x_1026_; size_t v___x_1027_; uint8_t v___x_1028_; 
lean_dec(v___x_1019_);
v___x_1022_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1023_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_834_);
v___x_1024_ = lean_uint64_to_usize(v___x_1023_);
v___x_1025_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_1018_, v___x_1024_, v_e_834_, v___x_1022_);
v___x_1026_ = lean_ptr_addr(v___x_1025_);
v___x_1027_ = lean_ptr_addr(v___x_1022_);
v___x_1028_ = lean_usize_dec_eq(v___x_1026_, v___x_1027_);
if (v___x_1028_ == 0)
{
lean_object* v___x_1029_; 
lean_dec_ref_known(v_e_834_, 2);
v___x_1029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1025_);
lean_ctor_set(v___x_1029_, 1, v_a_836_);
return v___x_1029_;
}
else
{
lean_object* v___x_1030_; 
lean_dec_ref(v___x_1025_);
lean_inc_ref(v_expr_1016_);
v___x_1030_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_expr_1016_, v_a_835_, v_a_836_);
if (lean_ptr_tag(v___x_1030_) == 0)
{
lean_object* v_a_1031_; lean_object* v_a_1032_; size_t v___x_1033_; size_t v___x_1034_; uint8_t v___x_1035_; 
v_a_1031_ = lean_ctor_get(v___x_1030_, 0);
lean_inc(v_a_1031_);
v_a_1032_ = lean_ctor_get(v___x_1030_, 1);
lean_inc(v_a_1032_);
lean_dec_ref_known(v___x_1030_, 2);
v___x_1033_ = lean_ptr_addr(v_expr_1016_);
v___x_1034_ = lean_ptr_addr(v_a_1031_);
v___x_1035_ = lean_usize_dec_eq(v___x_1033_, v___x_1034_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; lean_object* v___x_1037_; 
lean_inc(v_data_1015_);
v___x_1036_ = l_Lean_Expr_mdata___override(v_data_1015_, v_a_1031_);
v___x_1037_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_1036_, v_a_1032_);
return v___x_1037_;
}
else
{
lean_object* v___x_1038_; 
lean_dec(v_a_1031_);
lean_inc_ref(v_e_834_);
v___x_1038_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v_e_834_, v_a_1032_);
return v___x_1038_;
}
}
else
{
lean_dec_ref_known(v_e_834_, 2);
return v___x_1030_;
}
}
}
}
case 11:
{
lean_object* v_typeName_1039_; lean_object* v_idx_1040_; lean_object* v_struct_1041_; lean_object* v_map_1042_; lean_object* v_set_1043_; lean_object* v___x_1044_; 
v_typeName_1039_ = lean_ctor_get(v_e_834_, 0);
v_idx_1040_ = lean_ctor_get(v_e_834_, 1);
v_struct_1041_ = lean_ctor_get(v_e_834_, 2);
v_map_1042_ = lean_ctor_get(v_a_836_, 0);
v_set_1043_ = lean_ctor_get(v_a_836_, 1);
v___x_1044_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_map_1042_, v_e_834_);
if (lean_obj_tag(v___x_1044_) == 1)
{
lean_object* v_val_1045_; lean_object* v___x_1046_; 
lean_dec_ref_known(v_e_834_, 3);
v_val_1045_ = lean_ctor_get(v___x_1044_, 0);
lean_inc(v_val_1045_);
lean_dec_ref_known(v___x_1044_, 1);
v___x_1046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1046_, 0, v_val_1045_);
lean_ctor_set(v___x_1046_, 1, v_a_836_);
return v___x_1046_;
}
else
{
lean_object* v___x_1047_; uint64_t v___x_1048_; size_t v___x_1049_; lean_object* v___x_1050_; size_t v___x_1051_; size_t v___x_1052_; uint8_t v___x_1053_; 
lean_dec(v___x_1044_);
v___x_1047_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1048_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_834_);
v___x_1049_ = lean_uint64_to_usize(v___x_1048_);
v___x_1050_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_set_1043_, v___x_1049_, v_e_834_, v___x_1047_);
v___x_1051_ = lean_ptr_addr(v___x_1050_);
v___x_1052_ = lean_ptr_addr(v___x_1047_);
v___x_1053_ = lean_usize_dec_eq(v___x_1051_, v___x_1052_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; 
lean_dec_ref_known(v_e_834_, 3);
v___x_1054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1054_, 0, v___x_1050_);
lean_ctor_set(v___x_1054_, 1, v_a_836_);
return v___x_1054_;
}
else
{
uint8_t v_checkProj_1055_; 
lean_dec_ref(v___x_1050_);
v_checkProj_1055_ = lean_ctor_get_uint8(v_a_835_, sizeof(void*)*1 + 1);
if (v_checkProj_1055_ == 0)
{
lean_object* v___x_1056_; 
lean_inc_ref(v_struct_1041_);
v___x_1056_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_struct_1041_, v_a_835_, v_a_836_);
if (lean_ptr_tag(v___x_1056_) == 0)
{
lean_object* v_a_1057_; lean_object* v_a_1058_; size_t v___x_1059_; size_t v___x_1060_; uint8_t v___x_1061_; 
v_a_1057_ = lean_ctor_get(v___x_1056_, 0);
lean_inc(v_a_1057_);
v_a_1058_ = lean_ctor_get(v___x_1056_, 1);
lean_inc(v_a_1058_);
lean_dec_ref_known(v___x_1056_, 2);
v___x_1059_ = lean_ptr_addr(v_struct_1041_);
v___x_1060_ = lean_ptr_addr(v_a_1057_);
v___x_1061_ = lean_usize_dec_eq(v___x_1059_, v___x_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
lean_inc(v_idx_1040_);
lean_inc(v_typeName_1039_);
v___x_1062_ = l_Lean_Expr_proj___override(v_typeName_1039_, v_idx_1040_, v_a_1057_);
v___x_1063_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v___x_1062_, v_a_1058_);
return v___x_1063_;
}
else
{
lean_object* v___x_1064_; 
lean_dec(v_a_1057_);
lean_inc_ref(v_e_834_);
v___x_1064_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save___redArg(v_e_834_, v_e_834_, v_a_1058_);
return v___x_1064_;
}
}
else
{
lean_dec_ref_known(v_e_834_, 3);
return v___x_1056_;
}
}
else
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
lean_dec_ref_known(v_e_834_, 3);
v___x_1065_ = lean_box(0);
v___x_1066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
lean_ctor_set(v___x_1066_, 1, v_a_836_);
return v___x_1066_;
}
}
}
}
default: 
{
lean_object* v_map_1067_; lean_object* v_set_1068_; lean_object* v___x_1069_; 
v_map_1067_ = lean_ctor_get(v_a_836_, 0);
v_set_1068_ = lean_ctor_get(v_a_836_, 1);
v___x_1069_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(v_set_1068_, v_e_834_);
if (!lean_is_scalar(v___x_1069_))
{
lean_object* v_val_1082_; lean_object* v_fst_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1090_; 
lean_dec_ref(v_e_834_);
v_val_1082_ = lean_ctor_get(v___x_1069_, 0);
lean_inc(v_val_1082_);
lean_dec_ref_known(v___x_1069_, 1);
v_fst_1083_ = lean_ctor_get(v_val_1082_, 0);
v_isSharedCheck_1090_ = !lean_is_exclusive(v_val_1082_);
if (v_isSharedCheck_1090_ == 0)
{
lean_object* v_unused_1091_; 
v_unused_1091_ = lean_ctor_get(v_val_1082_, 1);
lean_dec(v_unused_1091_);
v___x_1085_ = v_val_1082_;
v_isShared_1086_ = v_isSharedCheck_1090_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_fst_1083_);
lean_dec(v_val_1082_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1090_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v___x_1088_; 
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 1, v_a_836_);
v___x_1088_ = v___x_1085_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1089_; 
v_reuseFailAlloc_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1089_, 0, v_fst_1083_);
lean_ctor_set(v_reuseFailAlloc_1089_, 1, v_a_836_);
v___x_1088_ = v_reuseFailAlloc_1089_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
return v___x_1088_;
}
}
}
else
{
lean_object* v___x_1071_; uint8_t v_isShared_1072_; uint8_t v_isSharedCheck_1079_; 
lean_inc_ref(v_set_1068_);
lean_inc_ref(v_map_1067_);
v_isSharedCheck_1079_ = !lean_is_exclusive(v_a_836_);
if (v_isSharedCheck_1079_ == 0)
{
lean_object* v_unused_1080_; lean_object* v_unused_1081_; 
v_unused_1080_ = lean_ctor_get(v_a_836_, 1);
lean_dec(v_unused_1080_);
v_unused_1081_ = lean_ctor_get(v_a_836_, 0);
lean_dec(v_unused_1081_);
v___x_1071_ = v_a_836_;
v_isShared_1072_ = v_isSharedCheck_1079_;
goto v_resetjp_1070_;
}
else
{
lean_dec(v_a_836_);
v___x_1071_ = lean_box(0);
v_isShared_1072_ = v_isSharedCheck_1079_;
goto v_resetjp_1070_;
}
v_resetjp_1070_:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1076_; 
v___x_1073_ = lean_box(0);
lean_inc_ref(v_e_834_);
v___x_1074_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_set_1068_, v_e_834_, v___x_1073_);
if (v_isShared_1072_ == 0)
{
lean_ctor_set(v___x_1071_, 1, v___x_1074_);
v___x_1076_ = v___x_1071_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v_map_1067_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v___x_1074_);
v___x_1076_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
lean_object* v___x_1077_; 
v___x_1077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1077_, 0, v_e_834_);
lean_ctor_set(v___x_1077_, 1, v___x_1076_);
return v___x_1077_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go___boxed(lean_object* v_e_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_e_1092_, v_a_1093_, v_a_1094_);
lean_dec_ref(v_a_1093_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0(lean_object* v_00_u03b2_1096_, lean_object* v_x_1097_, lean_object* v_x_1098_){
_start:
{
lean_object* v___x_1099_; 
v___x_1099_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___redArg(v_x_1097_, v_x_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0___boxed(lean_object* v_00_u03b2_1100_, lean_object* v_x_1101_, lean_object* v_x_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0(v_00_u03b2_1100_, v_x_1101_, v_x_1102_);
lean_dec_ref(v_x_1102_);
lean_dec_ref(v_x_1101_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1(lean_object* v_00_u03b2_1104_, lean_object* v_m_1105_, lean_object* v_a_1106_){
_start:
{
lean_object* v___x_1107_; 
v___x_1107_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___redArg(v_m_1105_, v_a_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1___boxed(lean_object* v_00_u03b2_1108_, lean_object* v_m_1109_, lean_object* v_a_1110_){
_start:
{
lean_object* v_res_1111_; 
v_res_1111_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1(v_00_u03b2_1108_, v_m_1109_, v_a_1110_);
lean_dec_ref(v_a_1110_);
lean_dec_ref(v_m_1109_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0(lean_object* v_00_u03b2_1112_, lean_object* v_x_1113_, size_t v_x_1114_, lean_object* v_x_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___redArg(v_x_1113_, v_x_1114_, v_x_1115_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1117_, lean_object* v_x_1118_, lean_object* v_x_1119_, lean_object* v_x_1120_){
_start:
{
size_t v_x_7725__boxed_1121_; lean_object* v_res_1122_; 
v_x_7725__boxed_1121_ = lean_unbox_usize(v_x_1119_);
lean_dec(v_x_1119_);
v_res_1122_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0(v_00_u03b2_1117_, v_x_1118_, v_x_7725__boxed_1121_, v_x_1120_);
lean_dec_ref(v_x_1120_);
lean_dec_ref(v_x_1118_);
return v_res_1122_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2(lean_object* v_00_u03b2_1123_, lean_object* v_a_1124_, lean_object* v_x_1125_){
_start:
{
lean_object* v___x_1126_; 
v___x_1126_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___redArg(v_a_1124_, v_x_1125_);
return v___x_1126_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1127_, lean_object* v_a_1128_, lean_object* v_x_1129_){
_start:
{
lean_object* v_res_1130_; 
v_res_1130_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__1_spec__2(v_00_u03b2_1127_, v_a_1128_, v_x_1129_);
lean_dec(v_x_1129_);
lean_dec_ref(v_a_1128_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1131_, lean_object* v_keys_1132_, lean_object* v_vals_1133_, lean_object* v_heq_1134_, lean_object* v_k_1135_, lean_object* v_miss_1136_, size_t v_i_1137_){
_start:
{
lean_object* v___x_1138_; 
v___x_1138_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___redArg(v_keys_1132_, v_vals_1133_, v_k_1135_, v_miss_1136_, v_i_1137_);
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1139_, lean_object* v_keys_1140_, lean_object* v_vals_1141_, lean_object* v_heq_1142_, lean_object* v_k_1143_, lean_object* v_miss_1144_, lean_object* v_i_1145_){
_start:
{
size_t v_i_boxed_1146_; lean_object* v_res_1147_; 
v_i_boxed_1146_ = lean_unbox_usize(v_i_1145_);
lean_dec(v_i_1145_);
v_res_1147_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go_spec__0_spec__0_spec__1(v_00_u03b2_1139_, v_keys_1140_, v_vals_1141_, v_heq_1142_, v_k_1143_, v_miss_1144_, v_i_boxed_1146_);
lean_dec(v_miss_1144_);
lean_dec_ref(v_k_1143_);
lean_dec_ref(v_vals_1141_);
lean_dec_ref(v_keys_1140_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlpha(lean_object* v_e_1148_, lean_object* v_cache_1149_, lean_object* v_ctx_1150_, lean_object* v_s_1151_){
_start:
{
lean_object* v___f_1152_; lean_object* v___f_1153_; lean_object* v___x_1154_; 
v___f_1152_ = ((lean_object*)(l_Lean_Meta_Sym_instBEqAlphaKey___closed__0));
v___f_1153_ = ((lean_object*)(l_Lean_Meta_Sym_instHashableAlphaKey___closed__0));
lean_inc_ref(v_e_1148_);
v___x_1154_ = l_Lean_PersistentHashMap_findEntry_x3f___redArg(v___f_1152_, v___f_1153_, v_s_1151_, v_e_1148_);
if (!lean_is_scalar(v___x_1154_))
{
lean_object* v_val_1178_; lean_object* v_fst_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1186_; 
lean_dec_ref(v_cache_1149_);
lean_dec_ref(v_e_1148_);
v_val_1178_ = lean_ctor_get(v___x_1154_, 0);
lean_inc(v_val_1178_);
lean_dec_ref_known(v___x_1154_, 1);
v_fst_1179_ = lean_ctor_get(v_val_1178_, 0);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_val_1178_);
if (v_isSharedCheck_1186_ == 0)
{
lean_object* v_unused_1187_; 
v_unused_1187_ = lean_ctor_get(v_val_1178_, 1);
lean_dec(v_unused_1187_);
v___x_1181_ = v_val_1178_;
v_isShared_1182_ = v_isSharedCheck_1186_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_fst_1179_);
lean_dec(v_val_1178_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1186_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1184_; 
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 1, v_s_1151_);
v___x_1184_ = v___x_1181_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v_fst_1179_);
lean_ctor_set(v_reuseFailAlloc_1185_, 1, v_s_1151_);
v___x_1184_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return v___x_1184_;
}
}
}
else
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1155_, 0, v_cache_1149_);
lean_ctor_set(v___x_1155_, 1, v_s_1151_);
v___x_1156_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_go(v_e_1148_, v_ctx_1150_, v___x_1155_);
if (lean_ptr_tag(v___x_1156_) == 0)
{
lean_object* v_a_1157_; lean_object* v_a_1158_; lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1166_; 
v_a_1157_ = lean_ctor_get(v___x_1156_, 1);
v_a_1158_ = lean_ctor_get(v___x_1156_, 0);
v_isSharedCheck_1166_ = !lean_is_exclusive(v___x_1156_);
if (v_isSharedCheck_1166_ == 0)
{
v___x_1160_ = v___x_1156_;
v_isShared_1161_ = v_isSharedCheck_1166_;
goto v_resetjp_1159_;
}
else
{
lean_inc(v_a_1157_);
lean_inc(v_a_1158_);
lean_dec(v___x_1156_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1166_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v_set_1162_; lean_object* v___x_1164_; 
v_set_1162_ = lean_ctor_get(v_a_1157_, 1);
lean_inc_ref(v_set_1162_);
lean_dec(v_a_1157_);
if (v_isShared_1161_ == 0)
{
lean_ctor_set(v___x_1160_, 1, v_set_1162_);
v___x_1164_ = v___x_1160_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v_a_1158_);
lean_ctor_set(v_reuseFailAlloc_1165_, 1, v_set_1162_);
v___x_1164_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
return v___x_1164_;
}
}
}
else
{
lean_object* v_a_1167_; lean_object* v___x_1169_; uint8_t v_isShared_1170_; uint8_t v_isSharedCheck_1176_; 
v_a_1167_ = lean_ctor_get(v___x_1156_, 1);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1156_);
if (v_isSharedCheck_1176_ == 0)
{
lean_object* v_unused_1177_; 
v_unused_1177_ = lean_ctor_get(v___x_1156_, 0);
lean_dec(v_unused_1177_);
v___x_1169_ = v___x_1156_;
v_isShared_1170_ = v_isSharedCheck_1176_;
goto v_resetjp_1168_;
}
else
{
lean_inc(v_a_1167_);
lean_dec(v___x_1156_);
v___x_1169_ = lean_box(0);
v_isShared_1170_ = v_isSharedCheck_1176_;
goto v_resetjp_1168_;
}
v_resetjp_1168_:
{
lean_object* v_map_1171_; lean_object* v_set_1172_; lean_object* v___x_1174_; 
v_map_1171_ = lean_ctor_get(v_a_1167_, 0);
lean_inc_ref(v_map_1171_);
v_set_1172_ = lean_ctor_get(v_a_1167_, 1);
lean_inc_ref(v_set_1172_);
lean_dec(v_a_1167_);
if (v_isShared_1170_ == 0)
{
lean_ctor_set(v___x_1169_, 1, v_set_1172_);
lean_ctor_set(v___x_1169_, 0, v_map_1171_);
v___x_1174_ = v___x_1169_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v_map_1171_);
lean_ctor_set(v_reuseFailAlloc_1175_, 1, v_set_1172_);
v___x_1174_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
return v___x_1174_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlpha___boxed(lean_object* v_e_1188_, lean_object* v_cache_1189_, lean_object* v_ctx_1190_, lean_object* v_s_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l_Lean_Meta_Sym_shareCommonAlpha(v_e_1188_, v_cache_1189_, v_ctx_1190_, v_s_1191_);
lean_dec_ref(v_ctx_1190_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(lean_object* v_e_1193_, lean_object* v_a_1194_){
_start:
{
lean_object* v___x_1195_; uint64_t v___x_1196_; size_t v___x_1197_; lean_object* v___x_1198_; size_t v___x_1199_; size_t v___x_1200_; uint8_t v___x_1201_; 
v___x_1195_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1196_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1193_);
v___x_1197_ = lean_uint64_to_usize(v___x_1196_);
v___x_1198_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1194_, v___x_1197_, v_e_1193_, v___x_1195_);
v___x_1199_ = lean_ptr_addr(v___x_1198_);
v___x_1200_ = lean_ptr_addr(v___x_1195_);
v___x_1201_ = lean_usize_dec_eq(v___x_1199_, v___x_1200_);
if (v___x_1201_ == 0)
{
lean_object* v___x_1202_; 
lean_dec_ref(v_e_1193_);
v___x_1202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1198_);
lean_ctor_set(v___x_1202_, 1, v_a_1194_);
return v___x_1202_;
}
else
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
lean_dec_ref(v___x_1198_);
v___x_1203_ = lean_box(0);
lean_inc_ref(v_e_1193_);
v___x_1204_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_a_1194_, v_e_1193_, v___x_1203_);
v___x_1205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1205_, 0, v_e_1193_);
lean_ctor_set(v___x_1205_, 1, v___x_1204_);
return v___x_1205_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc(lean_object* v_e_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_){
_start:
{
lean_object* v___x_1209_; 
v___x_1209_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1206_, v_a_1208_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___boxed(lean_object* v_e_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_){
_start:
{
lean_object* v_res_1213_; 
v_res_1213_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc(v_e_1210_, v_a_1211_, v_a_1212_);
lean_dec_ref(v_a_1211_);
return v_res_1213_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visitInc(lean_object* v_e_1214_, lean_object* v_k_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_){
_start:
{
lean_object* v___f_1218_; lean_object* v___x_1219_; uint64_t v___x_1220_; size_t v___x_1221_; lean_object* v___x_1222_; size_t v___x_1223_; size_t v___x_1224_; uint8_t v___x_1225_; 
v___f_1218_ = ((lean_object*)(l_Lean_Meta_Sym_instBEqAlphaKey___closed__0));
v___x_1219_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1220_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1214_);
v___x_1221_ = lean_uint64_to_usize(v___x_1220_);
lean_inc_ref(v_a_1217_);
v___x_1222_ = l_Lean_PersistentHashMap_findKeyDAux___redArg(v___f_1218_, v_a_1217_, v___x_1221_, v_e_1214_, v___x_1219_);
v___x_1223_ = lean_ptr_addr(v___x_1222_);
v___x_1224_ = lean_ptr_addr(v___x_1219_);
v___x_1225_ = lean_usize_dec_eq(v___x_1223_, v___x_1224_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; 
lean_dec_ref(v_k_1215_);
v___x_1226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1226_, 0, v___x_1222_);
lean_ctor_set(v___x_1226_, 1, v_a_1217_);
return v___x_1226_;
}
else
{
lean_object* v___x_1227_; 
lean_dec(v___x_1222_);
lean_inc_ref(v_a_1216_);
v___x_1227_ = lean_apply_2(v_k_1215_, v_a_1216_, v_a_1217_);
if (lean_ptr_tag(v___x_1227_) == 0)
{
lean_object* v_a_1228_; lean_object* v_a_1229_; lean_object* v___x_1230_; 
v_a_1228_ = lean_ctor_get(v___x_1227_, 0);
lean_inc(v_a_1228_);
v_a_1229_ = lean_ctor_get(v___x_1227_, 1);
lean_inc(v_a_1229_);
lean_dec_ref_known(v___x_1227_, 2);
v___x_1230_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_a_1228_, v_a_1229_);
return v___x_1230_;
}
else
{
return v___x_1227_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visitInc___boxed(lean_object* v_e_1231_, lean_object* v_k_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_visitInc(v_e_1231_, v_k_1232_, v_a_1233_, v_a_1234_);
lean_dec_ref(v_a_1233_);
return v_res_1235_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0(void){
_start:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1236_ = lean_box(0);
v___x_1237_ = lean_unsigned_to_nat(16u);
v___x_1238_ = lean_mk_array(v___x_1237_, v___x_1236_);
return v___x_1238_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1(void){
_start:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1239_ = lean_obj_once(&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0, &l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0_once, _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__0);
v___x_1240_ = lean_unsigned_to_nat(0u);
v___x_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1241_, 0, v___x_1240_);
lean_ctor_set(v___x_1241_, 1, v___x_1239_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(lean_object* v_e_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_){
_start:
{
switch(lean_ptr_tag(v_e_1242_))
{
case 4:
{
lean_object* v_declName_1245_; lean_object* v___x_1246_; uint64_t v___x_1247_; size_t v___x_1248_; lean_object* v___x_1249_; size_t v___x_1250_; size_t v___x_1251_; uint8_t v___x_1252_; 
v_declName_1245_ = lean_ctor_get(v_e_1242_, 0);
v___x_1246_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1247_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1242_);
v___x_1248_ = lean_uint64_to_usize(v___x_1247_);
v___x_1249_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1244_, v___x_1248_, v_e_1242_, v___x_1246_);
v___x_1250_ = lean_ptr_addr(v___x_1249_);
v___x_1251_ = lean_ptr_addr(v___x_1246_);
v___x_1252_ = lean_usize_dec_eq(v___x_1250_, v___x_1251_);
if (v___x_1252_ == 0)
{
lean_object* v___x_1253_; 
lean_dec_ref_known(v_e_1242_, 2);
v___x_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1249_);
lean_ctor_set(v___x_1253_, 1, v_a_1244_);
return v___x_1253_;
}
else
{
uint8_t v___x_1254_; 
lean_dec_ref(v___x_1249_);
lean_inc(v_declName_1245_);
v___x_1254_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_isReducible(v_a_1243_, v_declName_1245_);
if (v___x_1254_ == 0)
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; 
v___x_1255_ = lean_box(0);
lean_inc_ref(v_e_1242_);
v___x_1256_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__2___redArg(v_a_1244_, v_e_1242_, v___x_1255_);
v___x_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1257_, 0, v_e_1242_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
return v___x_1257_;
}
else
{
lean_object* v___x_1258_; lean_object* v___x_1259_; 
lean_dec_ref_known(v_e_1242_, 2);
v___x_1258_ = lean_obj_once(&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1, &l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1_once, _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1);
v___x_1259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1258_);
lean_ctor_set(v___x_1259_, 1, v_a_1244_);
return v___x_1259_;
}
}
}
case 5:
{
lean_object* v_fn_1260_; lean_object* v_arg_1261_; lean_object* v___x_1262_; uint64_t v___x_1263_; size_t v___x_1264_; lean_object* v___x_1265_; size_t v___x_1266_; size_t v___x_1267_; uint8_t v___x_1268_; 
v_fn_1260_ = lean_ctor_get(v_e_1242_, 0);
v_arg_1261_ = lean_ctor_get(v_e_1242_, 1);
v___x_1262_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1263_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1242_);
v___x_1264_ = lean_uint64_to_usize(v___x_1263_);
v___x_1265_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1244_, v___x_1264_, v_e_1242_, v___x_1262_);
v___x_1266_ = lean_ptr_addr(v___x_1265_);
v___x_1267_ = lean_ptr_addr(v___x_1262_);
v___x_1268_ = lean_usize_dec_eq(v___x_1266_, v___x_1267_);
if (v___x_1268_ == 0)
{
lean_object* v___x_1269_; 
lean_dec_ref_known(v_e_1242_, 2);
v___x_1269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1265_);
lean_ctor_set(v___x_1269_, 1, v_a_1244_);
return v___x_1269_;
}
else
{
lean_object* v___x_1270_; 
lean_dec_ref(v___x_1265_);
lean_inc_ref(v_fn_1260_);
v___x_1270_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_fn_1260_, v_a_1243_, v_a_1244_);
if (lean_ptr_tag(v___x_1270_) == 0)
{
lean_object* v_a_1271_; lean_object* v_a_1272_; lean_object* v___x_1273_; 
v_a_1271_ = lean_ctor_get(v___x_1270_, 0);
lean_inc(v_a_1271_);
v_a_1272_ = lean_ctor_get(v___x_1270_, 1);
lean_inc(v_a_1272_);
lean_dec_ref_known(v___x_1270_, 2);
lean_inc_ref(v_arg_1261_);
v___x_1273_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_arg_1261_, v_a_1243_, v_a_1272_);
if (lean_ptr_tag(v___x_1273_) == 0)
{
lean_object* v_a_1274_; lean_object* v_a_1275_; size_t v___x_1276_; size_t v___x_1277_; uint8_t v___x_1278_; 
v_a_1274_ = lean_ctor_get(v___x_1273_, 0);
lean_inc(v_a_1274_);
v_a_1275_ = lean_ctor_get(v___x_1273_, 1);
lean_inc(v_a_1275_);
lean_dec_ref_known(v___x_1273_, 2);
v___x_1276_ = lean_ptr_addr(v_fn_1260_);
v___x_1277_ = lean_ptr_addr(v_a_1271_);
v___x_1278_ = lean_usize_dec_eq(v___x_1276_, v___x_1277_);
if (v___x_1278_ == 0)
{
lean_object* v___x_1279_; lean_object* v___x_1280_; 
lean_dec_ref_known(v_e_1242_, 2);
v___x_1279_ = l_Lean_Expr_app___override(v_a_1271_, v_a_1274_);
v___x_1280_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1279_, v_a_1275_);
return v___x_1280_;
}
else
{
size_t v___x_1281_; size_t v___x_1282_; uint8_t v___x_1283_; 
v___x_1281_ = lean_ptr_addr(v_arg_1261_);
v___x_1282_ = lean_ptr_addr(v_a_1274_);
v___x_1283_ = lean_usize_dec_eq(v___x_1281_, v___x_1282_);
if (v___x_1283_ == 0)
{
lean_object* v___x_1284_; lean_object* v___x_1285_; 
lean_dec_ref_known(v_e_1242_, 2);
v___x_1284_ = l_Lean_Expr_app___override(v_a_1271_, v_a_1274_);
v___x_1285_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1284_, v_a_1275_);
return v___x_1285_;
}
else
{
lean_object* v___x_1286_; 
lean_dec(v_a_1274_);
lean_dec(v_a_1271_);
v___x_1286_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1242_, v_a_1275_);
return v___x_1286_;
}
}
}
else
{
lean_dec(v_a_1271_);
lean_dec_ref_known(v_e_1242_, 2);
return v___x_1273_;
}
}
else
{
lean_dec_ref_known(v_e_1242_, 2);
return v___x_1270_;
}
}
}
case 6:
{
lean_object* v_binderName_1287_; lean_object* v_binderType_1288_; lean_object* v_body_1289_; uint8_t v_binderInfo_1290_; lean_object* v___x_1291_; uint64_t v___x_1292_; size_t v___x_1293_; lean_object* v___x_1294_; size_t v___x_1295_; size_t v___x_1296_; uint8_t v___x_1297_; 
v_binderName_1287_ = lean_ctor_get(v_e_1242_, 0);
v_binderType_1288_ = lean_ctor_get(v_e_1242_, 1);
v_body_1289_ = lean_ctor_get(v_e_1242_, 2);
v_binderInfo_1290_ = lean_ctor_get_uint8(v_e_1242_, sizeof(void*)*3 + 8);
v___x_1291_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1292_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1242_);
v___x_1293_ = lean_uint64_to_usize(v___x_1292_);
v___x_1294_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1244_, v___x_1293_, v_e_1242_, v___x_1291_);
v___x_1295_ = lean_ptr_addr(v___x_1294_);
v___x_1296_ = lean_ptr_addr(v___x_1291_);
v___x_1297_ = lean_usize_dec_eq(v___x_1295_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; 
lean_dec_ref_known(v_e_1242_, 3);
v___x_1298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1298_, 0, v___x_1294_);
lean_ctor_set(v___x_1298_, 1, v_a_1244_);
return v___x_1298_;
}
else
{
lean_object* v___x_1299_; 
lean_dec_ref(v___x_1294_);
lean_inc_ref(v_binderType_1288_);
v___x_1299_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_binderType_1288_, v_a_1243_, v_a_1244_);
if (lean_ptr_tag(v___x_1299_) == 0)
{
lean_object* v_a_1300_; lean_object* v_a_1301_; lean_object* v___x_1302_; 
v_a_1300_ = lean_ctor_get(v___x_1299_, 0);
lean_inc(v_a_1300_);
v_a_1301_ = lean_ctor_get(v___x_1299_, 1);
lean_inc(v_a_1301_);
lean_dec_ref_known(v___x_1299_, 2);
lean_inc_ref(v_body_1289_);
v___x_1302_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_body_1289_, v_a_1243_, v_a_1301_);
if (lean_ptr_tag(v___x_1302_) == 0)
{
lean_object* v_a_1303_; lean_object* v_a_1304_; size_t v___x_1305_; size_t v___x_1306_; uint8_t v___x_1307_; 
v_a_1303_ = lean_ctor_get(v___x_1302_, 0);
lean_inc(v_a_1303_);
v_a_1304_ = lean_ctor_get(v___x_1302_, 1);
lean_inc(v_a_1304_);
lean_dec_ref_known(v___x_1302_, 2);
v___x_1305_ = lean_ptr_addr(v_binderType_1288_);
v___x_1306_ = lean_ptr_addr(v_a_1300_);
v___x_1307_ = lean_usize_dec_eq(v___x_1305_, v___x_1306_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1308_; lean_object* v___x_1309_; 
lean_inc(v_binderName_1287_);
lean_dec_ref_known(v_e_1242_, 3);
v___x_1308_ = l_Lean_Expr_lam___override(v_binderName_1287_, v_a_1300_, v_a_1303_, v_binderInfo_1290_);
v___x_1309_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1308_, v_a_1304_);
return v___x_1309_;
}
else
{
size_t v___x_1310_; size_t v___x_1311_; uint8_t v___x_1312_; 
v___x_1310_ = lean_ptr_addr(v_body_1289_);
v___x_1311_ = lean_ptr_addr(v_a_1303_);
v___x_1312_ = lean_usize_dec_eq(v___x_1310_, v___x_1311_);
if (v___x_1312_ == 0)
{
lean_object* v___x_1313_; lean_object* v___x_1314_; 
lean_inc(v_binderName_1287_);
lean_dec_ref_known(v_e_1242_, 3);
v___x_1313_ = l_Lean_Expr_lam___override(v_binderName_1287_, v_a_1300_, v_a_1303_, v_binderInfo_1290_);
v___x_1314_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1313_, v_a_1304_);
return v___x_1314_;
}
else
{
uint8_t v___x_1315_; 
v___x_1315_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1290_, v_binderInfo_1290_);
if (v___x_1315_ == 0)
{
lean_object* v___x_1316_; lean_object* v___x_1317_; 
lean_inc(v_binderName_1287_);
lean_dec_ref_known(v_e_1242_, 3);
v___x_1316_ = l_Lean_Expr_lam___override(v_binderName_1287_, v_a_1300_, v_a_1303_, v_binderInfo_1290_);
v___x_1317_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1316_, v_a_1304_);
return v___x_1317_;
}
else
{
lean_object* v___x_1318_; 
lean_dec(v_a_1303_);
lean_dec(v_a_1300_);
v___x_1318_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1242_, v_a_1304_);
return v___x_1318_;
}
}
}
}
else
{
lean_dec(v_a_1300_);
lean_dec_ref_known(v_e_1242_, 3);
return v___x_1302_;
}
}
else
{
lean_dec_ref_known(v_e_1242_, 3);
return v___x_1299_;
}
}
}
case 7:
{
lean_object* v_binderName_1319_; lean_object* v_binderType_1320_; lean_object* v_body_1321_; uint8_t v_binderInfo_1322_; lean_object* v___x_1323_; uint64_t v___x_1324_; size_t v___x_1325_; lean_object* v___x_1326_; size_t v___x_1327_; size_t v___x_1328_; uint8_t v___x_1329_; 
v_binderName_1319_ = lean_ctor_get(v_e_1242_, 0);
v_binderType_1320_ = lean_ctor_get(v_e_1242_, 1);
v_body_1321_ = lean_ctor_get(v_e_1242_, 2);
v_binderInfo_1322_ = lean_ctor_get_uint8(v_e_1242_, sizeof(void*)*3 + 8);
v___x_1323_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1324_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1242_);
v___x_1325_ = lean_uint64_to_usize(v___x_1324_);
v___x_1326_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1244_, v___x_1325_, v_e_1242_, v___x_1323_);
v___x_1327_ = lean_ptr_addr(v___x_1326_);
v___x_1328_ = lean_ptr_addr(v___x_1323_);
v___x_1329_ = lean_usize_dec_eq(v___x_1327_, v___x_1328_);
if (v___x_1329_ == 0)
{
lean_object* v___x_1330_; 
lean_dec_ref_known(v_e_1242_, 3);
v___x_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1330_, 0, v___x_1326_);
lean_ctor_set(v___x_1330_, 1, v_a_1244_);
return v___x_1330_;
}
else
{
lean_object* v___x_1331_; 
lean_dec_ref(v___x_1326_);
lean_inc_ref(v_binderType_1320_);
v___x_1331_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_binderType_1320_, v_a_1243_, v_a_1244_);
if (lean_ptr_tag(v___x_1331_) == 0)
{
lean_object* v_a_1332_; lean_object* v_a_1333_; lean_object* v___x_1334_; 
v_a_1332_ = lean_ctor_get(v___x_1331_, 0);
lean_inc(v_a_1332_);
v_a_1333_ = lean_ctor_get(v___x_1331_, 1);
lean_inc(v_a_1333_);
lean_dec_ref_known(v___x_1331_, 2);
lean_inc_ref(v_body_1321_);
v___x_1334_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_body_1321_, v_a_1243_, v_a_1333_);
if (lean_ptr_tag(v___x_1334_) == 0)
{
lean_object* v_a_1335_; lean_object* v_a_1336_; size_t v___x_1337_; size_t v___x_1338_; uint8_t v___x_1339_; 
v_a_1335_ = lean_ctor_get(v___x_1334_, 0);
lean_inc(v_a_1335_);
v_a_1336_ = lean_ctor_get(v___x_1334_, 1);
lean_inc(v_a_1336_);
lean_dec_ref_known(v___x_1334_, 2);
v___x_1337_ = lean_ptr_addr(v_binderType_1320_);
v___x_1338_ = lean_ptr_addr(v_a_1332_);
v___x_1339_ = lean_usize_dec_eq(v___x_1337_, v___x_1338_);
if (v___x_1339_ == 0)
{
lean_object* v___x_1340_; lean_object* v___x_1341_; 
lean_inc(v_binderName_1319_);
lean_dec_ref_known(v_e_1242_, 3);
v___x_1340_ = l_Lean_Expr_forallE___override(v_binderName_1319_, v_a_1332_, v_a_1335_, v_binderInfo_1322_);
v___x_1341_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1340_, v_a_1336_);
return v___x_1341_;
}
else
{
size_t v___x_1342_; size_t v___x_1343_; uint8_t v___x_1344_; 
v___x_1342_ = lean_ptr_addr(v_body_1321_);
v___x_1343_ = lean_ptr_addr(v_a_1335_);
v___x_1344_ = lean_usize_dec_eq(v___x_1342_, v___x_1343_);
if (v___x_1344_ == 0)
{
lean_object* v___x_1345_; lean_object* v___x_1346_; 
lean_inc(v_binderName_1319_);
lean_dec_ref_known(v_e_1242_, 3);
v___x_1345_ = l_Lean_Expr_forallE___override(v_binderName_1319_, v_a_1332_, v_a_1335_, v_binderInfo_1322_);
v___x_1346_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1345_, v_a_1336_);
return v___x_1346_;
}
else
{
uint8_t v___x_1347_; 
v___x_1347_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1322_, v_binderInfo_1322_);
if (v___x_1347_ == 0)
{
lean_object* v___x_1348_; lean_object* v___x_1349_; 
lean_inc(v_binderName_1319_);
lean_dec_ref_known(v_e_1242_, 3);
v___x_1348_ = l_Lean_Expr_forallE___override(v_binderName_1319_, v_a_1332_, v_a_1335_, v_binderInfo_1322_);
v___x_1349_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1348_, v_a_1336_);
return v___x_1349_;
}
else
{
lean_object* v___x_1350_; 
lean_dec(v_a_1335_);
lean_dec(v_a_1332_);
v___x_1350_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1242_, v_a_1336_);
return v___x_1350_;
}
}
}
}
else
{
lean_dec(v_a_1332_);
lean_dec_ref_known(v_e_1242_, 3);
return v___x_1334_;
}
}
else
{
lean_dec_ref_known(v_e_1242_, 3);
return v___x_1331_;
}
}
}
case 8:
{
lean_object* v_declName_1351_; lean_object* v_type_1352_; lean_object* v_value_1353_; lean_object* v_body_1354_; uint8_t v_nondep_1355_; lean_object* v___x_1356_; uint64_t v___x_1357_; size_t v___x_1358_; lean_object* v___x_1359_; size_t v___x_1360_; size_t v___x_1361_; uint8_t v___x_1362_; 
v_declName_1351_ = lean_ctor_get(v_e_1242_, 0);
v_type_1352_ = lean_ctor_get(v_e_1242_, 1);
v_value_1353_ = lean_ctor_get(v_e_1242_, 2);
v_body_1354_ = lean_ctor_get(v_e_1242_, 3);
v_nondep_1355_ = lean_ctor_get_uint8(v_e_1242_, sizeof(void*)*4 + 8);
v___x_1356_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1357_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1242_);
v___x_1358_ = lean_uint64_to_usize(v___x_1357_);
v___x_1359_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1244_, v___x_1358_, v_e_1242_, v___x_1356_);
v___x_1360_ = lean_ptr_addr(v___x_1359_);
v___x_1361_ = lean_ptr_addr(v___x_1356_);
v___x_1362_ = lean_usize_dec_eq(v___x_1360_, v___x_1361_);
if (v___x_1362_ == 0)
{
lean_object* v___x_1363_; 
lean_dec_ref_known(v_e_1242_, 4);
v___x_1363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1359_);
lean_ctor_set(v___x_1363_, 1, v_a_1244_);
return v___x_1363_;
}
else
{
lean_object* v___x_1364_; 
lean_dec_ref(v___x_1359_);
lean_inc_ref(v_type_1352_);
v___x_1364_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_type_1352_, v_a_1243_, v_a_1244_);
if (lean_ptr_tag(v___x_1364_) == 0)
{
lean_object* v_a_1365_; lean_object* v_a_1366_; lean_object* v___x_1367_; 
v_a_1365_ = lean_ctor_get(v___x_1364_, 0);
lean_inc(v_a_1365_);
v_a_1366_ = lean_ctor_get(v___x_1364_, 1);
lean_inc(v_a_1366_);
lean_dec_ref_known(v___x_1364_, 2);
lean_inc_ref(v_value_1353_);
v___x_1367_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_value_1353_, v_a_1243_, v_a_1366_);
if (lean_ptr_tag(v___x_1367_) == 0)
{
lean_object* v_a_1368_; lean_object* v_a_1369_; lean_object* v___x_1370_; 
v_a_1368_ = lean_ctor_get(v___x_1367_, 0);
lean_inc(v_a_1368_);
v_a_1369_ = lean_ctor_get(v___x_1367_, 1);
lean_inc(v_a_1369_);
lean_dec_ref_known(v___x_1367_, 2);
lean_inc_ref(v_body_1354_);
v___x_1370_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_body_1354_, v_a_1243_, v_a_1369_);
if (lean_ptr_tag(v___x_1370_) == 0)
{
lean_object* v_a_1371_; lean_object* v_a_1372_; size_t v___x_1373_; size_t v___x_1374_; uint8_t v___x_1375_; 
v_a_1371_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_a_1371_);
v_a_1372_ = lean_ctor_get(v___x_1370_, 1);
lean_inc(v_a_1372_);
lean_dec_ref_known(v___x_1370_, 2);
v___x_1373_ = lean_ptr_addr(v_type_1352_);
v___x_1374_ = lean_ptr_addr(v_a_1365_);
v___x_1375_ = lean_usize_dec_eq(v___x_1373_, v___x_1374_);
if (v___x_1375_ == 0)
{
lean_object* v___x_1376_; lean_object* v___x_1377_; 
lean_inc(v_declName_1351_);
lean_dec_ref_known(v_e_1242_, 4);
v___x_1376_ = l_Lean_Expr_letE___override(v_declName_1351_, v_a_1365_, v_a_1368_, v_a_1371_, v_nondep_1355_);
v___x_1377_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1376_, v_a_1372_);
return v___x_1377_;
}
else
{
size_t v___x_1378_; size_t v___x_1379_; uint8_t v___x_1380_; 
v___x_1378_ = lean_ptr_addr(v_value_1353_);
v___x_1379_ = lean_ptr_addr(v_a_1368_);
v___x_1380_ = lean_usize_dec_eq(v___x_1378_, v___x_1379_);
if (v___x_1380_ == 0)
{
lean_object* v___x_1381_; lean_object* v___x_1382_; 
lean_inc(v_declName_1351_);
lean_dec_ref_known(v_e_1242_, 4);
v___x_1381_ = l_Lean_Expr_letE___override(v_declName_1351_, v_a_1365_, v_a_1368_, v_a_1371_, v_nondep_1355_);
v___x_1382_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1381_, v_a_1372_);
return v___x_1382_;
}
else
{
size_t v___x_1383_; size_t v___x_1384_; uint8_t v___x_1385_; 
v___x_1383_ = lean_ptr_addr(v_body_1354_);
v___x_1384_ = lean_ptr_addr(v_a_1371_);
v___x_1385_ = lean_usize_dec_eq(v___x_1383_, v___x_1384_);
if (v___x_1385_ == 0)
{
lean_object* v___x_1386_; lean_object* v___x_1387_; 
lean_inc(v_declName_1351_);
lean_dec_ref_known(v_e_1242_, 4);
v___x_1386_ = l_Lean_Expr_letE___override(v_declName_1351_, v_a_1365_, v_a_1368_, v_a_1371_, v_nondep_1355_);
v___x_1387_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1386_, v_a_1372_);
return v___x_1387_;
}
else
{
lean_object* v___x_1388_; 
lean_dec(v_a_1371_);
lean_dec(v_a_1368_);
lean_dec(v_a_1365_);
v___x_1388_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1242_, v_a_1372_);
return v___x_1388_;
}
}
}
}
else
{
lean_dec(v_a_1368_);
lean_dec(v_a_1365_);
lean_dec_ref_known(v_e_1242_, 4);
return v___x_1370_;
}
}
else
{
lean_dec(v_a_1365_);
lean_dec_ref_known(v_e_1242_, 4);
return v___x_1367_;
}
}
else
{
lean_dec_ref_known(v_e_1242_, 4);
return v___x_1364_;
}
}
}
case 10:
{
lean_object* v_data_1389_; lean_object* v_expr_1390_; lean_object* v___x_1391_; uint64_t v___x_1392_; size_t v___x_1393_; lean_object* v___x_1394_; size_t v___x_1395_; size_t v___x_1396_; uint8_t v___x_1397_; 
v_data_1389_ = lean_ctor_get(v_e_1242_, 0);
v_expr_1390_ = lean_ctor_get(v_e_1242_, 1);
v___x_1391_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1392_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1242_);
v___x_1393_ = lean_uint64_to_usize(v___x_1392_);
v___x_1394_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1244_, v___x_1393_, v_e_1242_, v___x_1391_);
v___x_1395_ = lean_ptr_addr(v___x_1394_);
v___x_1396_ = lean_ptr_addr(v___x_1391_);
v___x_1397_ = lean_usize_dec_eq(v___x_1395_, v___x_1396_);
if (v___x_1397_ == 0)
{
lean_object* v___x_1398_; 
lean_dec_ref_known(v_e_1242_, 2);
v___x_1398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1394_);
lean_ctor_set(v___x_1398_, 1, v_a_1244_);
return v___x_1398_;
}
else
{
lean_object* v___x_1399_; 
lean_dec_ref(v___x_1394_);
lean_inc_ref(v_expr_1390_);
v___x_1399_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_expr_1390_, v_a_1243_, v_a_1244_);
if (lean_ptr_tag(v___x_1399_) == 0)
{
lean_object* v_a_1400_; lean_object* v_a_1401_; size_t v___x_1402_; size_t v___x_1403_; uint8_t v___x_1404_; 
v_a_1400_ = lean_ctor_get(v___x_1399_, 0);
lean_inc(v_a_1400_);
v_a_1401_ = lean_ctor_get(v___x_1399_, 1);
lean_inc(v_a_1401_);
lean_dec_ref_known(v___x_1399_, 2);
v___x_1402_ = lean_ptr_addr(v_expr_1390_);
v___x_1403_ = lean_ptr_addr(v_a_1400_);
v___x_1404_ = lean_usize_dec_eq(v___x_1402_, v___x_1403_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1405_; lean_object* v___x_1406_; 
lean_inc(v_data_1389_);
lean_dec_ref_known(v_e_1242_, 2);
v___x_1405_ = l_Lean_Expr_mdata___override(v_data_1389_, v_a_1400_);
v___x_1406_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1405_, v_a_1401_);
return v___x_1406_;
}
else
{
lean_object* v___x_1407_; 
lean_dec(v_a_1400_);
v___x_1407_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1242_, v_a_1401_);
return v___x_1407_;
}
}
else
{
lean_dec_ref_known(v_e_1242_, 2);
return v___x_1399_;
}
}
}
case 11:
{
lean_object* v_typeName_1408_; lean_object* v_idx_1409_; lean_object* v_struct_1410_; lean_object* v___x_1411_; uint64_t v___x_1412_; size_t v___x_1413_; lean_object* v___x_1414_; size_t v___x_1415_; size_t v___x_1416_; uint8_t v___x_1417_; 
v_typeName_1408_ = lean_ctor_get(v_e_1242_, 0);
v_idx_1409_ = lean_ctor_get(v_e_1242_, 1);
v_struct_1410_ = lean_ctor_get(v_e_1242_, 2);
v___x_1411_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_dummy;
v___x_1412_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_alphaHash(v_e_1242_);
v___x_1413_ = lean_uint64_to_usize(v___x_1412_);
v___x_1414_ = l_Lean_PersistentHashMap_findKeyDAux___at___00__private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_save_spec__0___redArg(v_a_1244_, v___x_1413_, v_e_1242_, v___x_1411_);
v___x_1415_ = lean_ptr_addr(v___x_1414_);
v___x_1416_ = lean_ptr_addr(v___x_1411_);
v___x_1417_ = lean_usize_dec_eq(v___x_1415_, v___x_1416_);
if (v___x_1417_ == 0)
{
lean_object* v___x_1418_; 
lean_dec_ref_known(v_e_1242_, 3);
v___x_1418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1418_, 0, v___x_1414_);
lean_ctor_set(v___x_1418_, 1, v_a_1244_);
return v___x_1418_;
}
else
{
uint8_t v_checkProj_1419_; 
lean_dec_ref(v___x_1414_);
v_checkProj_1419_ = lean_ctor_get_uint8(v_a_1243_, sizeof(void*)*1 + 1);
if (v_checkProj_1419_ == 0)
{
lean_object* v___x_1420_; 
lean_inc_ref(v_struct_1410_);
v___x_1420_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_struct_1410_, v_a_1243_, v_a_1244_);
if (lean_ptr_tag(v___x_1420_) == 0)
{
lean_object* v_a_1421_; lean_object* v_a_1422_; size_t v___x_1423_; size_t v___x_1424_; uint8_t v___x_1425_; 
v_a_1421_ = lean_ctor_get(v___x_1420_, 0);
lean_inc(v_a_1421_);
v_a_1422_ = lean_ctor_get(v___x_1420_, 1);
lean_inc(v_a_1422_);
lean_dec_ref_known(v___x_1420_, 2);
v___x_1423_ = lean_ptr_addr(v_struct_1410_);
v___x_1424_ = lean_ptr_addr(v_a_1421_);
v___x_1425_ = lean_usize_dec_eq(v___x_1423_, v___x_1424_);
if (v___x_1425_ == 0)
{
lean_object* v___x_1426_; lean_object* v___x_1427_; 
lean_inc(v_idx_1409_);
lean_inc(v_typeName_1408_);
lean_dec_ref_known(v_e_1242_, 3);
v___x_1426_ = l_Lean_Expr_proj___override(v_typeName_1408_, v_idx_1409_, v_a_1421_);
v___x_1427_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v___x_1426_, v_a_1422_);
return v___x_1427_;
}
else
{
lean_object* v___x_1428_; 
lean_dec(v_a_1421_);
v___x_1428_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1242_, v_a_1422_);
return v___x_1428_;
}
}
else
{
lean_dec_ref_known(v_e_1242_, 3);
return v___x_1420_;
}
}
else
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
lean_dec_ref_known(v_e_1242_, 3);
v___x_1429_ = lean_obj_once(&l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1, &l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1_once, _init_l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___closed__1);
v___x_1430_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1429_);
lean_ctor_set(v___x_1430_, 1, v_a_1244_);
return v___x_1430_;
}
}
}
default: 
{
lean_object* v___x_1431_; 
v___x_1431_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_saveInc___redArg(v_e_1242_, v_a_1244_);
return v___x_1431_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go___boxed(lean_object* v_e_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_){
_start:
{
lean_object* v_res_1435_; 
v_res_1435_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_e_1432_, v_a_1433_, v_a_1434_);
lean_dec_ref(v_a_1433_);
return v_res_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlphaInc(lean_object* v_e_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_){
_start:
{
lean_object* v___x_1439_; 
v___x_1439_ = l___private_Lean_Meta_Sym_AlphaShareCommon_0__Lean_Meta_Sym_shareCommonAlphaInc_go(v_e_1436_, v_a_1437_, v_a_1438_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_shareCommonAlphaInc___boxed(lean_object* v_e_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l_Lean_Meta_Sym_shareCommonAlphaInc(v_e_1440_, v_a_1441_, v_a_1442_);
lean_dec_ref(v_a_1441_);
return v_res_1443_;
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
