// Lean compiler output
// Module: Lean.Meta.Sym.Simp.CongrInfo
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.FunInfo import Lean.Util.CollectLooseBVars import Init.Omega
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Meta_instBEqCongrArgKind_beq(uint8_t, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getCongrSimpKinds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrSimpCore_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getForallBody(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_getForallArity(lean_object*);
lean_object* l_Lean_Expr_looseBVarMask(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrSimpForConst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrTheoremInfo(lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0(uint8_t, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getCongrInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getCongrInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__0_value;
static const lean_string_object l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fixedPrefix "};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "interlaced "};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8;
static const lean_string_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "congrTheorem "};
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData(lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_instToMessageDataCongrInfo___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq(lean_object* v_argKinds_1_, lean_object* v_pre_2_, lean_object* v_i_3_){
_start:
{
lean_object* v___x_4_; uint8_t v___x_5_; 
v___x_4_ = lean_array_get_size(v_argKinds_1_);
v___x_5_ = lean_nat_dec_lt(v_i_3_, v___x_4_);
if (v___x_5_ == 0)
{
lean_object* v___x_6_; 
lean_dec(v_i_3_);
v___x_6_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6_, 0, v_pre_2_);
return v___x_6_;
}
else
{
lean_object* v___x_7_; uint8_t v___x_8_; 
v___x_7_ = lean_array_fget_borrowed(v_argKinds_1_, v_i_3_);
v___x_8_ = lean_unbox(v___x_7_);
if (v___x_8_ == 2)
{
lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_9_ = lean_unsigned_to_nat(1u);
v___x_10_ = lean_nat_add(v_i_3_, v___x_9_);
lean_dec(v_i_3_);
v_i_3_ = v___x_10_;
goto _start;
}
else
{
lean_object* v___x_12_; 
lean_dec(v_i_3_);
lean_dec(v_pre_2_);
v___x_12_ = lean_box(0);
return v___x_12_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq___boxed(lean_object* v_argKinds_13_, lean_object* v_pre_14_, lean_object* v_i_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq(v_argKinds_13_, v_pre_14_, v_i_15_);
lean_dec_ref(v_argKinds_13_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go(lean_object* v_argKinds_17_, lean_object* v_i_18_){
_start:
{
lean_object* v___x_19_; uint8_t v___x_20_; 
v___x_19_ = lean_array_get_size(v_argKinds_17_);
v___x_20_ = lean_nat_dec_lt(v_i_18_, v___x_19_);
if (v___x_20_ == 0)
{
lean_object* v___x_21_; 
lean_dec(v_i_18_);
v___x_21_ = lean_box(0);
return v___x_21_;
}
else
{
lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_22_ = lean_array_fget_borrowed(v_argKinds_17_, v_i_18_);
v___x_23_ = lean_unbox(v___x_22_);
switch(v___x_23_)
{
case 0:
{
lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_24_ = lean_unsigned_to_nat(1u);
v___x_25_ = lean_nat_add(v_i_18_, v___x_24_);
lean_dec(v_i_18_);
v_i_18_ = v___x_25_;
goto _start;
}
case 2:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_unsigned_to_nat(1u);
v___x_28_ = lean_nat_add(v_i_18_, v___x_27_);
v___x_29_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_goEq(v_argKinds_17_, v_i_18_, v___x_28_);
return v___x_29_;
}
default: 
{
lean_object* v___x_30_; 
lean_dec(v_i_18_);
v___x_30_ = lean_box(0);
return v___x_30_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go___boxed(lean_object* v_argKinds_31_, lean_object* v_i_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go(v_argKinds_31_, v_i_32_);
lean_dec_ref(v_argKinds_31_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f(lean_object* v_argKinds_34_){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = lean_unsigned_to_nat(0u);
v___x_36_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f_go(v_argKinds_34_, v___x_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f___boxed(lean_object* v_argKinds_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f(v_argKinds_37_);
lean_dec_ref(v_argKinds_37_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrTheoremInfo(lean_object* v_thm_39_){
_start:
{
lean_object* v_type_40_; lean_object* v___x_41_; lean_object* v_rhs_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v_type_40_ = lean_ctor_get(v_thm_39_, 0);
v___x_41_ = l_Lean_Expr_getForallBody(v_type_40_);
v_rhs_42_ = l_Lean_Expr_appArg_x21(v___x_41_);
lean_dec_ref(v___x_41_);
lean_inc_ref(v_type_40_);
v___x_43_ = l_Lean_Expr_getForallArity(v_type_40_);
v___x_44_ = l_Lean_Expr_looseBVarMask(v_rhs_42_, v___x_43_);
lean_dec(v___x_43_);
lean_dec_ref(v_rhs_42_);
v___x_45_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_45_, 0, v_thm_39_);
lean_ctor_set(v___x_45_, 1, v___x_44_);
return v___x_45_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(lean_object* v_xs_46_, lean_object* v_ys_47_, lean_object* v_x_48_){
_start:
{
lean_object* v_zero_49_; uint8_t v_isZero_50_; 
v_zero_49_ = lean_unsigned_to_nat(0u);
v_isZero_50_ = lean_nat_dec_eq(v_x_48_, v_zero_49_);
if (v_isZero_50_ == 1)
{
lean_dec(v_x_48_);
return v_isZero_50_;
}
else
{
lean_object* v_one_51_; lean_object* v_n_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; uint8_t v___x_56_; uint8_t v___x_57_; 
v_one_51_ = lean_unsigned_to_nat(1u);
v_n_52_ = lean_nat_sub(v_x_48_, v_one_51_);
lean_dec(v_x_48_);
v___x_53_ = lean_array_fget_borrowed(v_xs_46_, v_n_52_);
v___x_54_ = lean_array_fget_borrowed(v_ys_47_, v_n_52_);
v___x_55_ = lean_unbox(v___x_53_);
v___x_56_ = lean_unbox(v___x_54_);
v___x_57_ = l_Lean_Meta_instBEqCongrArgKind_beq(v___x_55_, v___x_56_);
if (v___x_57_ == 0)
{
lean_dec(v_n_52_);
return v___x_57_;
}
else
{
v_x_48_ = v_n_52_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg___boxed(lean_object* v_xs_59_, lean_object* v_ys_60_, lean_object* v_x_61_){
_start:
{
uint8_t v_res_62_; lean_object* v_r_63_; 
v_res_62_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(v_xs_59_, v_ys_60_, v_x_61_);
lean_dec_ref(v_ys_60_);
lean_dec_ref(v_xs_59_);
v_r_63_ = lean_box(v_res_62_);
return v_r_63_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0(uint8_t v___y_64_, uint8_t v_a_65_, lean_object* v_as_66_, size_t v_i_67_, size_t v_stop_68_){
_start:
{
uint8_t v___x_69_; 
v___x_69_ = lean_usize_dec_eq(v_i_67_, v_stop_68_);
if (v___x_69_ == 0)
{
uint8_t v___x_70_; uint8_t v___y_72_; lean_object* v___x_76_; uint8_t v___x_77_; uint8_t v___x_78_; uint8_t v___x_79_; 
v___x_70_ = 1;
v___x_76_ = lean_array_uget_borrowed(v_as_66_, v_i_67_);
v___x_77_ = 0;
v___x_78_ = lean_unbox(v___x_76_);
v___x_79_ = l_Lean_Meta_instBEqCongrArgKind_beq(v___x_78_, v___x_77_);
if (v___x_79_ == 0)
{
v___y_72_ = v___y_64_;
goto v___jp_71_;
}
else
{
v___y_72_ = v_a_65_;
goto v___jp_71_;
}
v___jp_71_:
{
if (v___y_72_ == 0)
{
size_t v___x_73_; size_t v___x_74_; 
v___x_73_ = ((size_t)1ULL);
v___x_74_ = lean_usize_add(v_i_67_, v___x_73_);
v_i_67_ = v___x_74_;
goto _start;
}
else
{
return v___x_70_;
}
}
}
else
{
uint8_t v___x_80_; 
v___x_80_ = 0;
return v___x_80_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0___boxed(lean_object* v___y_81_, lean_object* v_a_82_, lean_object* v_as_83_, lean_object* v_i_84_, lean_object* v_stop_85_){
_start:
{
uint8_t v___y_5161__boxed_86_; uint8_t v_a_5162__boxed_87_; size_t v_i_boxed_88_; size_t v_stop_boxed_89_; uint8_t v_res_90_; lean_object* v_r_91_; 
v___y_5161__boxed_86_ = lean_unbox(v___y_81_);
v_a_5162__boxed_87_ = lean_unbox(v_a_82_);
v_i_boxed_88_ = lean_unbox_usize(v_i_84_);
lean_dec(v_i_84_);
v_stop_boxed_89_ = lean_unbox_usize(v_stop_85_);
lean_dec(v_stop_85_);
v_res_90_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0(v___y_5161__boxed_86_, v_a_5162__boxed_87_, v_as_83_, v_i_boxed_88_, v_stop_boxed_89_);
lean_dec_ref(v_as_83_);
v_r_91_ = lean_box(v_res_90_);
return v_r_91_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1(size_t v_sz_92_, size_t v_i_93_, lean_object* v_bs_94_){
_start:
{
uint8_t v___x_95_; 
v___x_95_ = lean_usize_dec_lt(v_i_93_, v_sz_92_);
if (v___x_95_ == 0)
{
return v_bs_94_;
}
else
{
lean_object* v_v_96_; lean_object* v___x_97_; lean_object* v_bs_x27_98_; uint8_t v___x_99_; uint8_t v___x_100_; uint8_t v___x_101_; size_t v___x_102_; size_t v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v_v_96_ = lean_array_uget(v_bs_94_, v_i_93_);
v___x_97_ = lean_unsigned_to_nat(0u);
v_bs_x27_98_ = lean_array_uset(v_bs_94_, v_i_93_, v___x_97_);
v___x_99_ = 2;
v___x_100_ = lean_unbox(v_v_96_);
lean_dec(v_v_96_);
v___x_101_ = l_Lean_Meta_instBEqCongrArgKind_beq(v___x_100_, v___x_99_);
v___x_102_ = ((size_t)1ULL);
v___x_103_ = lean_usize_add(v_i_93_, v___x_102_);
v___x_104_ = lean_box(v___x_101_);
v___x_105_ = lean_array_uset(v_bs_x27_98_, v_i_93_, v___x_104_);
v_i_93_ = v___x_103_;
v_bs_94_ = v___x_105_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1___boxed(lean_object* v_sz_107_, lean_object* v_i_108_, lean_object* v_bs_109_){
_start:
{
size_t v_sz_boxed_110_; size_t v_i_boxed_111_; lean_object* v_res_112_; 
v_sz_boxed_110_ = lean_unbox_usize(v_sz_107_);
lean_dec(v_sz_107_);
v_i_boxed_111_ = lean_unbox_usize(v_i_108_);
lean_dec(v_i_108_);
v_res_112_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1(v_sz_boxed_110_, v_i_boxed_111_, v_bs_109_);
return v_res_112_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2(uint8_t v_a_113_, lean_object* v_as_114_, size_t v_i_115_, size_t v_stop_116_){
_start:
{
uint8_t v___x_117_; 
v___x_117_ = lean_usize_dec_eq(v_i_115_, v_stop_116_);
if (v___x_117_ == 0)
{
uint8_t v___x_118_; uint8_t v___y_120_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_118_ = 1;
v___x_124_ = lean_array_uget_borrowed(v_as_114_, v_i_115_);
v___x_125_ = lean_unbox(v___x_124_);
switch(v___x_125_)
{
case 0:
{
v___y_120_ = v_a_113_;
goto v___jp_119_;
}
case 2:
{
v___y_120_ = v_a_113_;
goto v___jp_119_;
}
default: 
{
return v___x_118_;
}
}
v___jp_119_:
{
if (v___y_120_ == 0)
{
size_t v___x_121_; size_t v___x_122_; 
v___x_121_ = ((size_t)1ULL);
v___x_122_ = lean_usize_add(v_i_115_, v___x_121_);
v_i_115_ = v___x_122_;
goto _start;
}
else
{
return v___x_118_;
}
}
}
else
{
uint8_t v___x_126_; 
v___x_126_ = 0;
return v___x_126_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2___boxed(lean_object* v_a_127_, lean_object* v_as_128_, lean_object* v_i_129_, lean_object* v_stop_130_){
_start:
{
uint8_t v_a_5211__boxed_131_; size_t v_i_boxed_132_; size_t v_stop_boxed_133_; uint8_t v_res_134_; lean_object* v_r_135_; 
v_a_5211__boxed_131_ = lean_unbox(v_a_127_);
v_i_boxed_132_ = lean_unbox_usize(v_i_129_);
lean_dec(v_i_129_);
v_stop_boxed_133_ = lean_unbox_usize(v_stop_130_);
lean_dec(v_stop_130_);
v_res_134_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2(v_a_5211__boxed_131_, v_as_128_, v_i_boxed_132_, v_stop_boxed_133_);
lean_dec_ref(v_as_128_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(lean_object* v_f_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
lean_object* v___y_142_; uint8_t v___y_143_; 
lean_inc_ref(v_f_136_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_f_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
if (v___y_143_ == 0)
{
uint8_t v___x_144_; 
v___x_144_ = lean_unbox(v___y_142_);
if (v___x_144_ == 0)
{
uint8_t v___x_145_; lean_object* v___x_146_; lean_object* v___y_147_; uint8_t v___y_148_; 
v___x_145_ = 1;
v___x_146_ = lean_box(0);
lean_inc_ref(v_f_136_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v_f_136_, v___x_146_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
v___y_147_ = _res.v0;
v___y_148_ = _res.v1;
}
if (v___y_148_ == 0)
{
lean_object* v___y_149_; uint8_t v___y_150_; 
lean_inc_ref(v_f_136_);
{
struct lean_results_1 _res = l_Lean_Meta_getCongrSimpKinds(v_f_136_, v___y_147_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
if (v___y_150_ == 0)
{
lean_object* v___y_155_; lean_object* v___y_156_; lean_object* v___y_157_; lean_object* v___y_158_; lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___y_170_; uint8_t v___x_185_; 
v___x_167_ = lean_unsigned_to_nat(0u);
v___x_168_ = lean_array_get_size(v___y_149_);
v___x_185_ = lean_nat_dec_lt(v___x_167_, v___x_168_);
if (v___x_185_ == 0)
{
lean_dec(v___y_147_);
lean_dec_ref(v_f_136_);
v___y_170_ = v___x_145_;
goto v___jp_169_;
}
else
{
if (v___x_185_ == 0)
{
lean_dec(v___y_147_);
lean_dec_ref(v_f_136_);
v___y_170_ = v___x_145_;
goto v___jp_169_;
}
else
{
size_t v___x_186_; size_t v___x_187_; uint8_t v___x_188_; uint8_t v___x_189_; 
v___x_186_ = ((size_t)0ULL);
v___x_187_ = lean_usize_of_nat(v___x_168_);
v___x_188_ = lean_unbox(v___y_142_);
v___x_189_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__2(v___x_188_, v___y_149_, v___x_186_, v___x_187_);
if (v___x_189_ == 0)
{
lean_dec(v___y_147_);
lean_dec_ref(v_f_136_);
v___y_170_ = v___x_185_;
goto v___jp_169_;
}
else
{
lean_dec(v___y_142_);
if (lean_ptr_tag(v_f_136_) == 4)
{
lean_object* v_declName_190_; lean_object* v_us_191_; lean_object* v___y_192_; uint8_t v___y_193_; 
v_declName_190_ = lean_ctor_get(v_f_136_, 0);
v_us_191_ = lean_ctor_get(v_f_136_, 1);
lean_inc(v_us_191_);
lean_inc(v_declName_190_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpForConst_x3f(v_declName_190_, v_us_191_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
if (v___y_193_ == 0)
{
if (lean_obj_tag(v___y_192_) == 1)
{
lean_object* v_val_194_; lean_object* v_argKinds_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_val_194_ = lean_ctor_get(v___y_192_, 0);
lean_inc(v_val_194_);
lean_dec_ref_known(v___y_192_, 1);
v_argKinds_195_ = lean_ctor_get(v_val_194_, 2);
v___x_196_ = lean_array_get_size(v_argKinds_195_);
v___x_197_ = lean_nat_dec_eq(v___x_196_, v___x_168_);
if (v___x_197_ == 0)
{
lean_dec(v_val_194_);
v___y_155_ = v_a_137_;
v___y_156_ = v_a_138_;
v___y_157_ = v_a_139_;
v___y_158_ = v_a_140_;
goto v___jp_154_;
}
else
{
uint8_t v___x_198_; 
v___x_198_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(v_argKinds_195_, v___y_149_, v___x_196_);
if (v___x_198_ == 0)
{
lean_dec(v_val_194_);
v___y_155_ = v_a_137_;
v___y_156_ = v_a_138_;
v___y_157_ = v_a_139_;
v___y_158_ = v_a_140_;
goto v___jp_154_;
}
else
{
lean_object* v___x_199_; uint8_t v_tag_200_; 
lean_dec_ref_known(v_f_136_, 2);
lean_dec(v___y_149_);
lean_dec(v___y_147_);
v___x_199_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrTheoremInfo(v_val_194_);
v_tag_200_ = 0;
struct lean_results_1 _res = {v___x_199_, v_tag_200_};
return _res;
}
}
}
else
{
lean_dec(v___y_192_);
v___y_155_ = v_a_137_;
v___y_156_ = v_a_138_;
v___y_157_ = v_a_139_;
v___y_158_ = v_a_140_;
goto v___jp_154_;
}
}
else
{
uint8_t v_tag_201_; 
lean_dec_ref_known(v_f_136_, 2);
lean_dec(v___y_149_);
lean_dec(v___y_147_);
v_tag_201_ = 1;
struct lean_results_1 _res = {v___y_192_, v_tag_201_};
return _res;
}
}
else
{
v___y_155_ = v_a_137_;
v___y_156_ = v_a_138_;
v___y_157_ = v_a_139_;
v___y_158_ = v_a_140_;
goto v___jp_154_;
}
}
}
}
v___jp_151_:
{
lean_object* v___x_152_; uint8_t v_tag_153_; 
v___x_152_ = lean_box(0);
v_tag_153_ = 0;
struct lean_results_1 _res = {v___x_152_, v_tag_153_};
return _res;
}
v___jp_154_:
{
lean_object* v___y_159_; uint8_t v___y_160_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpCore_x3f(v_f_136_, v___y_147_, v___y_149_, v___x_145_, v___y_155_, v___y_156_, v___y_157_, v___y_158_);
v___y_159_ = _res.v0;
v___y_160_ = _res.v1;
}
if (v___y_160_ == 0)
{
if (lean_obj_tag(v___y_159_) == 1)
{
lean_object* v_val_161_; lean_object* v___x_162_; uint8_t v_tag_163_; 
v_val_161_ = lean_ctor_get(v___y_159_, 0);
lean_inc(v_val_161_);
lean_dec_ref_known(v___y_159_, 1);
v___x_162_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrTheoremInfo(v_val_161_);
v_tag_163_ = 0;
struct lean_results_1 _res = {v___x_162_, v_tag_163_};
return _res;
}
else
{
lean_object* v___x_164_; uint8_t v_tag_165_; 
lean_dec(v___y_159_);
v___x_164_ = lean_box(0);
v_tag_165_ = 0;
struct lean_results_1 _res = {v___x_164_, v_tag_165_};
return _res;
}
}
else
{
uint8_t v_tag_166_; 
v_tag_166_ = 1;
struct lean_results_1 _res = {v___y_159_, v_tag_166_};
return _res;
}
}
v___jp_169_:
{
uint8_t v___x_171_; 
v___x_171_ = lean_nat_dec_lt(v___x_167_, v___x_168_);
if (v___x_171_ == 0)
{
lean_dec(v___y_149_);
lean_dec(v___y_142_);
goto v___jp_151_;
}
else
{
if (v___x_171_ == 0)
{
lean_dec(v___y_149_);
lean_dec(v___y_142_);
goto v___jp_151_;
}
else
{
size_t v___x_172_; size_t v___x_173_; uint8_t v___x_174_; uint8_t v___x_175_; 
v___x_172_ = ((size_t)0ULL);
v___x_173_ = lean_usize_of_nat(v___x_168_);
v___x_174_ = lean_unbox(v___y_142_);
lean_dec(v___y_142_);
v___x_175_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__0(v___y_170_, v___x_174_, v___y_149_, v___x_172_, v___x_173_);
if (v___x_175_ == 0)
{
lean_dec(v___y_149_);
goto v___jp_151_;
}
else
{
lean_object* v___x_176_; 
v___x_176_ = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_isFixedPrefix_x3f(v___y_149_);
if (lean_obj_tag(v___x_176_) == 1)
{
lean_object* v_val_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v_tag_180_; 
lean_dec(v___y_149_);
v_val_177_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_val_177_);
lean_dec_ref_known(v___x_176_, 1);
v___x_178_ = lean_nat_sub(v___x_168_, v_val_177_);
v___x_179_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_179_, 0, v_val_177_);
lean_ctor_set(v___x_179_, 1, v___x_178_);
v_tag_180_ = 0;
struct lean_results_1 _res = {v___x_179_, v_tag_180_};
return _res;
}
else
{
size_t v_sz_181_; lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v_tag_184_; 
lean_dec(v___x_176_);
v_sz_181_ = lean_array_size(v___y_149_);
v___x_182_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__1(v_sz_181_, v___x_172_, v___y_149_);
v___x_183_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_183_, 0, v___x_182_);
v_tag_184_ = 0;
struct lean_results_1 _res = {v___x_183_, v_tag_184_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_202_; 
lean_dec(v___y_147_);
lean_dec(v___y_142_);
lean_dec_ref(v_f_136_);
v_tag_202_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_202_};
return _res;
}
}
else
{
uint8_t v_tag_203_; 
lean_dec(v___y_142_);
lean_dec_ref(v_f_136_);
v_tag_203_ = 1;
struct lean_results_1 _res = {v___y_147_, v_tag_203_};
return _res;
}
}
else
{
lean_object* v___x_204_; uint8_t v_tag_205_; 
lean_dec(v___y_142_);
lean_dec_ref(v_f_136_);
v___x_204_ = lean_box(0);
v_tag_205_ = 0;
struct lean_results_1 _res = {v___x_204_, v_tag_205_};
return _res;
}
}
else
{
uint8_t v_tag_206_; 
lean_dec_ref(v_f_136_);
v_tag_206_ = 1;
struct lean_results_1 _res = {v___y_142_, v_tag_206_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg___boxed(lean_object* v_f_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(v_f_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_a_208_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo(lean_object* v_f_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_){
_start:
{
return l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(v_f_214_, v_a_217_, v_a_218_, v_a_219_, v_a_220_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___boxed(lean_object* v_f_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_){
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo(v_f_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_);
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
lean_dec(v_a_230_);
lean_dec_ref(v_a_229_);
lean_dec(v_a_228_);
lean_dec_ref(v_a_227_);
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
return v_res_232_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3(lean_object* v_xs_233_, lean_object* v_ys_234_, lean_object* v_hsz_235_, lean_object* v_x_236_, lean_object* v_x_237_){
_start:
{
uint8_t v___x_238_; 
v___x_238_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___redArg(v_xs_233_, v_ys_234_, v_x_236_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3___boxed(lean_object* v_xs_239_, lean_object* v_ys_240_, lean_object* v_hsz_241_, lean_object* v_x_242_, lean_object* v_x_243_){
_start:
{
uint8_t v_res_244_; lean_object* v_r_245_; 
v_res_244_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo_spec__3(v_xs_239_, v_ys_240_, v_hsz_241_, v_x_242_, v_x_243_);
lean_dec_ref(v_ys_240_);
lean_dec_ref(v_xs_239_);
v_r_245_ = lean_box(v_res_244_);
return v_r_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_246_, lean_object* v_x_247_, lean_object* v_x_248_, lean_object* v_x_249_){
_start:
{
lean_object* v_ks_250_; lean_object* v_vs_251_; lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_277_; 
v_ks_250_ = lean_ctor_get(v_x_246_, 0);
v_vs_251_ = lean_ctor_get(v_x_246_, 1);
v_isSharedCheck_277_ = !lean_is_exclusive(v_x_246_);
if (v_isSharedCheck_277_ == 0)
{
v___x_253_ = v_x_246_;
v_isShared_254_ = v_isSharedCheck_277_;
goto v_resetjp_252_;
}
else
{
lean_inc(v_vs_251_);
lean_inc(v_ks_250_);
lean_dec(v_x_246_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_277_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
lean_object* v___x_255_; uint8_t v___x_256_; 
v___x_255_ = lean_array_get_size(v_ks_250_);
v___x_256_ = lean_nat_dec_lt(v_x_247_, v___x_255_);
if (v___x_256_ == 0)
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_260_; 
lean_dec(v_x_247_);
v___x_257_ = lean_array_push(v_ks_250_, v_x_248_);
v___x_258_ = lean_array_push(v_vs_251_, v_x_249_);
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 1, v___x_258_);
lean_ctor_set(v___x_253_, 0, v___x_257_);
v___x_260_ = v___x_253_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_261_, 1, v___x_258_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
else
{
lean_object* v_k_x27_262_; size_t v___x_263_; size_t v___x_264_; uint8_t v___x_265_; 
v_k_x27_262_ = lean_array_fget_borrowed(v_ks_250_, v_x_247_);
v___x_263_ = lean_ptr_addr(v_x_248_);
v___x_264_ = lean_ptr_addr(v_k_x27_262_);
v___x_265_ = lean_usize_dec_eq(v___x_263_, v___x_264_);
if (v___x_265_ == 0)
{
lean_object* v___x_267_; 
if (v_isShared_254_ == 0)
{
v___x_267_ = v___x_253_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v_ks_250_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_vs_251_);
v___x_267_ = v_reuseFailAlloc_271_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_268_ = lean_unsigned_to_nat(1u);
v___x_269_ = lean_nat_add(v_x_247_, v___x_268_);
lean_dec(v_x_247_);
v_x_246_ = v___x_267_;
v_x_247_ = v___x_269_;
goto _start;
}
}
else
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_275_; 
v___x_272_ = lean_array_fset(v_ks_250_, v_x_247_, v_x_248_);
v___x_273_ = lean_array_fset(v_vs_251_, v_x_247_, v_x_249_);
lean_dec(v_x_247_);
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 1, v___x_273_);
lean_ctor_set(v___x_253_, 0, v___x_272_);
v___x_275_ = v___x_253_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v___x_272_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v___x_273_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4___redArg(lean_object* v_n_278_, lean_object* v_k_279_, lean_object* v_v_280_){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_281_ = lean_unsigned_to_nat(0u);
v___x_282_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5___redArg(v_n_278_, v___x_281_, v_k_279_, v_v_280_);
return v___x_282_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_283_; 
v___x_283_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(lean_object* v_x_284_, size_t v_x_285_, size_t v_x_286_, lean_object* v_x_287_, lean_object* v_x_288_){
_start:
{
if (lean_ptr_tag(v_x_284_) == 0)
{
lean_object* v_es_289_; size_t v___x_290_; size_t v___x_291_; lean_object* v_j_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v_es_289_ = lean_ctor_get(v_x_284_, 0);
v___x_290_ = ((size_t)31ULL);
v___x_291_ = lean_usize_land(v_x_285_, v___x_290_);
v_j_292_ = lean_usize_to_nat(v___x_291_);
v___x_293_ = lean_array_get_size(v_es_289_);
v___x_294_ = lean_nat_dec_lt(v_j_292_, v___x_293_);
if (v___x_294_ == 0)
{
lean_dec(v_j_292_);
lean_dec(v_x_288_);
lean_dec_ref(v_x_287_);
return v_x_284_;
}
else
{
lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_336_; 
lean_inc_ref(v_es_289_);
v_isSharedCheck_336_ = !lean_is_exclusive(v_x_284_);
if (v_isSharedCheck_336_ == 0)
{
lean_object* v_unused_337_; 
v_unused_337_ = lean_ctor_get(v_x_284_, 0);
lean_dec(v_unused_337_);
v___x_296_ = v_x_284_;
v_isShared_297_ = v_isSharedCheck_336_;
goto v_resetjp_295_;
}
else
{
lean_dec(v_x_284_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_336_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v_xs_298_; lean_object* v_v_299_; lean_object* v___x_300_; lean_object* v_xs_x27_301_; lean_object* v___y_303_; 
v_xs_298_ = lean_ensure_exclusive_array(v_es_289_);
v_v_299_ = lean_array_fget_borrowed(v_xs_298_, v_j_292_);
v___x_300_ = lean_box(0);
v_xs_x27_301_ = lean_array_fset_exclusive_no_dec(v_xs_298_, v_j_292_, v___x_300_);
switch(lean_obj_tag(v_v_299_))
{
case 0:
{
lean_object* v_key_308_; lean_object* v_val_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_321_; 
v_key_308_ = lean_ctor_get(v_v_299_, 0);
v_val_309_ = lean_ctor_get(v_v_299_, 1);
v_isSharedCheck_321_ = !lean_is_exclusive(v_v_299_);
if (v_isSharedCheck_321_ == 0)
{
v___x_311_ = v_v_299_;
v_isShared_312_ = v_isSharedCheck_321_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_val_309_);
lean_inc(v_key_308_);
lean_dec(v_v_299_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_321_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
size_t v___x_313_; size_t v___x_314_; uint8_t v___x_315_; 
v___x_313_ = lean_ptr_addr(v_x_287_);
v___x_314_ = lean_ptr_addr(v_key_308_);
v___x_315_ = lean_usize_dec_eq(v___x_313_, v___x_314_);
if (v___x_315_ == 0)
{
lean_object* v___x_316_; lean_object* v___x_317_; 
lean_del_object(v___x_311_);
v___x_316_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_308_, v_val_309_, v_x_287_, v_x_288_);
v___x_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_317_, 0, v___x_316_);
v___y_303_ = v___x_317_;
goto v___jp_302_;
}
else
{
lean_object* v___x_319_; 
lean_dec(v_val_309_);
lean_dec(v_key_308_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 1, v_x_288_);
lean_ctor_set(v___x_311_, 0, v_x_287_);
v___x_319_ = v___x_311_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_x_287_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v_x_288_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
v___y_303_ = v___x_319_;
goto v___jp_302_;
}
}
}
}
case 1:
{
lean_object* v_node_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_334_; 
v_node_322_ = lean_ctor_get(v_v_299_, 0);
v_isSharedCheck_334_ = !lean_is_exclusive(v_v_299_);
if (v_isSharedCheck_334_ == 0)
{
v___x_324_ = v_v_299_;
v_isShared_325_ = v_isSharedCheck_334_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_node_322_);
lean_dec(v_v_299_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_334_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
size_t v___x_326_; size_t v___x_327_; size_t v___x_328_; size_t v___x_329_; lean_object* v___x_330_; lean_object* v___x_332_; 
v___x_326_ = ((size_t)5ULL);
v___x_327_ = lean_usize_shift_right(v_x_285_, v___x_326_);
v___x_328_ = ((size_t)1ULL);
v___x_329_ = lean_usize_add(v_x_286_, v___x_328_);
v___x_330_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_node_322_, v___x_327_, v___x_329_, v_x_287_, v_x_288_);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 0, v___x_330_);
v___x_332_ = v___x_324_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v___x_330_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
v___y_303_ = v___x_332_;
goto v___jp_302_;
}
}
}
case 2:
{
lean_object* v___x_335_; 
v___x_335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_335_, 0, v_x_287_);
lean_ctor_set(v___x_335_, 1, v_x_288_);
v___y_303_ = v___x_335_;
goto v___jp_302_;
}
default: LEAN_UNREACHABLE();
}
v___jp_302_:
{
lean_object* v___x_304_; lean_object* v___x_306_; 
v___x_304_ = lean_array_fset(v_xs_x27_301_, v_j_292_, v___y_303_);
lean_dec(v_j_292_);
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 0, v___x_304_);
v___x_306_ = v___x_296_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v___x_304_);
v___x_306_ = v_reuseFailAlloc_307_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
return v___x_306_;
}
}
}
}
}
else
{
lean_object* v_ks_338_; lean_object* v_vs_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_357_; 
v_ks_338_ = lean_ctor_get(v_x_284_, 0);
v_vs_339_ = lean_ctor_get(v_x_284_, 1);
v_isSharedCheck_357_ = !lean_is_exclusive(v_x_284_);
if (v_isSharedCheck_357_ == 0)
{
v___x_341_ = v_x_284_;
v_isShared_342_ = v_isSharedCheck_357_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_vs_339_);
lean_inc(v_ks_338_);
lean_dec(v_x_284_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_357_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_344_; 
if (v_isShared_342_ == 0)
{
v___x_344_ = v___x_341_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v_ks_338_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v_vs_339_);
v___x_344_ = v_reuseFailAlloc_356_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
lean_object* v_newNode_345_; size_t v___x_346_; uint8_t v___x_347_; 
v_newNode_345_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4___redArg(v___x_344_, v_x_287_, v_x_288_);
v___x_346_ = ((size_t)7ULL);
v___x_347_ = lean_usize_dec_le(v___x_346_, v_x_286_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; lean_object* v___x_349_; uint8_t v___x_350_; 
v___x_348_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_345_);
v___x_349_ = lean_unsigned_to_nat(4u);
v___x_350_ = lean_nat_dec_lt(v___x_348_, v___x_349_);
lean_dec(v___x_348_);
if (v___x_350_ == 0)
{
lean_object* v_ks_351_; lean_object* v_vs_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v_ks_351_ = lean_ctor_get(v_newNode_345_, 0);
lean_inc_ref(v_ks_351_);
v_vs_352_ = lean_ctor_get(v_newNode_345_, 1);
lean_inc_ref(v_vs_352_);
lean_dec_ref(v_newNode_345_);
v___x_353_ = lean_unsigned_to_nat(0u);
v___x_354_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___closed__0);
v___x_355_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(v_x_286_, v_ks_351_, v_vs_352_, v___x_353_, v___x_354_);
lean_dec_ref(v_vs_352_);
lean_dec_ref(v_ks_351_);
return v___x_355_;
}
else
{
return v_newNode_345_;
}
}
else
{
return v_newNode_345_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(size_t v_depth_358_, lean_object* v_keys_359_, lean_object* v_vals_360_, lean_object* v_i_361_, lean_object* v_entries_362_){
_start:
{
lean_object* v___x_363_; uint8_t v___x_364_; 
v___x_363_ = lean_array_get_size(v_keys_359_);
v___x_364_ = lean_nat_dec_lt(v_i_361_, v___x_363_);
if (v___x_364_ == 0)
{
lean_dec(v_i_361_);
return v_entries_362_;
}
else
{
lean_object* v_k_365_; lean_object* v_v_366_; size_t v___x_367_; size_t v___x_368_; size_t v___x_369_; uint64_t v___x_370_; size_t v_h_371_; size_t v___x_372_; lean_object* v___x_373_; size_t v___x_374_; size_t v___x_375_; size_t v___x_376_; size_t v_h_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v_k_365_ = lean_array_fget_borrowed(v_keys_359_, v_i_361_);
v_v_366_ = lean_array_fget_borrowed(v_vals_360_, v_i_361_);
v___x_367_ = lean_ptr_addr(v_k_365_);
v___x_368_ = ((size_t)3ULL);
v___x_369_ = lean_usize_shift_right(v___x_367_, v___x_368_);
v___x_370_ = lean_usize_to_uint64(v___x_369_);
v_h_371_ = lean_uint64_to_usize(v___x_370_);
v___x_372_ = ((size_t)5ULL);
v___x_373_ = lean_unsigned_to_nat(1u);
v___x_374_ = ((size_t)1ULL);
v___x_375_ = lean_usize_sub(v_depth_358_, v___x_374_);
v___x_376_ = lean_usize_mul(v___x_372_, v___x_375_);
v_h_377_ = lean_usize_shift_right(v_h_371_, v___x_376_);
v___x_378_ = lean_nat_add(v_i_361_, v___x_373_);
lean_dec(v_i_361_);
lean_inc(v_v_366_);
lean_inc(v_k_365_);
v___x_379_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_entries_362_, v_h_377_, v_depth_358_, v_k_365_, v_v_366_);
v_i_361_ = v___x_378_;
v_entries_362_ = v___x_379_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_381_, lean_object* v_keys_382_, lean_object* v_vals_383_, lean_object* v_i_384_, lean_object* v_entries_385_){
_start:
{
size_t v_depth_boxed_386_; lean_object* v_res_387_; 
v_depth_boxed_386_ = lean_unbox_usize(v_depth_381_);
lean_dec(v_depth_381_);
v_res_387_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(v_depth_boxed_386_, v_keys_382_, v_vals_383_, v_i_384_, v_entries_385_);
lean_dec_ref(v_vals_383_);
lean_dec_ref(v_keys_382_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg___boxed(lean_object* v_x_388_, lean_object* v_x_389_, lean_object* v_x_390_, lean_object* v_x_391_, lean_object* v_x_392_){
_start:
{
size_t v_x_2312__boxed_393_; size_t v_x_2313__boxed_394_; lean_object* v_res_395_; 
v_x_2312__boxed_393_ = lean_unbox_usize(v_x_389_);
lean_dec(v_x_389_);
v_x_2313__boxed_394_ = lean_unbox_usize(v_x_390_);
lean_dec(v_x_390_);
v_res_395_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_x_388_, v_x_2312__boxed_393_, v_x_2313__boxed_394_, v_x_391_, v_x_392_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1___redArg(lean_object* v_x_396_, lean_object* v_x_397_, lean_object* v_x_398_){
_start:
{
size_t v___x_399_; size_t v___x_400_; size_t v___x_401_; uint64_t v___x_402_; size_t v___x_403_; size_t v___x_404_; lean_object* v___x_405_; 
v___x_399_ = lean_ptr_addr(v_x_397_);
v___x_400_ = ((size_t)3ULL);
v___x_401_ = lean_usize_shift_right(v___x_399_, v___x_400_);
v___x_402_ = lean_usize_to_uint64(v___x_401_);
v___x_403_ = lean_uint64_to_usize(v___x_402_);
v___x_404_ = ((size_t)1ULL);
v___x_405_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_x_396_, v___x_403_, v___x_404_, v_x_397_, v_x_398_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_406_, lean_object* v_vals_407_, lean_object* v_k_408_, lean_object* v_miss_409_, size_t v_i_410_){
_start:
{
size_t v___x_411_; uint8_t v___x_412_; 
v___x_411_ = lean_array_size(v_keys_406_);
v___x_412_ = lean_usize_dec_lt(v_i_410_, v___x_411_);
if (v___x_412_ == 0)
{
lean_inc(v_miss_409_);
return v_miss_409_;
}
else
{
lean_object* v_key_413_; size_t v___x_414_; size_t v___x_415_; uint8_t v___x_416_; 
v_key_413_ = lean_array_uget_borrowed(v_keys_406_, v_i_410_);
v___x_414_ = lean_ptr_addr(v_k_408_);
v___x_415_ = lean_ptr_addr(v_key_413_);
v___x_416_ = lean_usize_dec_eq(v___x_414_, v___x_415_);
if (v___x_416_ == 0)
{
size_t v___x_417_; size_t v___x_418_; 
v___x_417_ = ((size_t)1ULL);
v___x_418_ = lean_usize_add(v_i_410_, v___x_417_);
v_i_410_ = v___x_418_;
goto _start;
}
else
{
lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_420_ = lean_array_uget_borrowed(v_vals_407_, v_i_410_);
lean_inc(v___x_420_);
v___x_421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_421_, 0, v___x_420_);
return v___x_421_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_422_, lean_object* v_vals_423_, lean_object* v_k_424_, lean_object* v_miss_425_, lean_object* v_i_426_){
_start:
{
size_t v_i_boxed_427_; lean_object* v_res_428_; 
v_i_boxed_427_ = lean_unbox_usize(v_i_426_);
lean_dec(v_i_426_);
v_res_428_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(v_keys_422_, v_vals_423_, v_k_424_, v_miss_425_, v_i_boxed_427_);
lean_dec(v_miss_425_);
lean_dec_ref(v_k_424_);
lean_dec_ref(v_vals_423_);
lean_dec_ref(v_keys_422_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(lean_object* v_x_429_, size_t v_x_430_, lean_object* v_x_431_){
_start:
{
if (lean_ptr_tag(v_x_429_) == 0)
{
lean_object* v_es_432_; lean_object* v___x_433_; size_t v___x_434_; size_t v___x_435_; lean_object* v_j_436_; lean_object* v___x_437_; 
v_es_432_ = lean_ctor_get(v_x_429_, 0);
v___x_433_ = lean_box(2);
v___x_434_ = ((size_t)31ULL);
v___x_435_ = lean_usize_land(v_x_430_, v___x_434_);
v_j_436_ = lean_usize_to_nat(v___x_435_);
v___x_437_ = lean_array_get_borrowed(v___x_433_, v_es_432_, v_j_436_);
lean_dec(v_j_436_);
switch(lean_obj_tag(v___x_437_))
{
case 0:
{
lean_object* v_key_438_; lean_object* v_val_439_; size_t v___x_440_; size_t v___x_441_; uint8_t v___x_442_; 
v_key_438_ = lean_ctor_get(v___x_437_, 0);
v_val_439_ = lean_ctor_get(v___x_437_, 1);
v___x_440_ = lean_ptr_addr(v_x_431_);
v___x_441_ = lean_ptr_addr(v_key_438_);
v___x_442_ = lean_usize_dec_eq(v___x_440_, v___x_441_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; 
v___x_443_ = lean_box(0);
return v___x_443_;
}
else
{
lean_object* v___x_444_; 
lean_inc(v_val_439_);
v___x_444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_444_, 0, v_val_439_);
return v___x_444_;
}
}
case 1:
{
lean_object* v_node_445_; size_t v___x_446_; size_t v___x_447_; 
v_node_445_ = lean_ctor_get(v___x_437_, 0);
v___x_446_ = ((size_t)5ULL);
v___x_447_ = lean_usize_shift_right(v_x_430_, v___x_446_);
v_x_429_ = v_node_445_;
v_x_430_ = v___x_447_;
goto _start;
}
case 2:
{
lean_object* v___x_449_; 
v___x_449_ = lean_box(0);
return v___x_449_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_450_; lean_object* v_vs_451_; lean_object* v___x_452_; size_t v_i_453_; lean_object* v___x_454_; 
v_ks_450_ = lean_ctor_get(v_x_429_, 0);
v_vs_451_ = lean_ctor_get(v_x_429_, 1);
v___x_452_ = lean_box(0);
v_i_453_ = ((size_t)0ULL);
v___x_454_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(v_ks_450_, v_vs_451_, v_x_431_, v___x_452_, v_i_453_);
return v___x_454_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg___boxed(lean_object* v_x_455_, lean_object* v_x_456_, lean_object* v_x_457_){
_start:
{
size_t v_x_2513__boxed_458_; lean_object* v_res_459_; 
v_x_2513__boxed_458_ = lean_unbox_usize(v_x_456_);
lean_dec(v_x_456_);
v_res_459_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(v_x_455_, v_x_2513__boxed_458_, v_x_457_);
lean_dec_ref(v_x_457_);
lean_dec_ref(v_x_455_);
return v_res_459_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(lean_object* v_x_460_, lean_object* v_x_461_){
_start:
{
size_t v___x_462_; size_t v___x_463_; size_t v___x_464_; uint64_t v___x_465_; size_t v___x_466_; lean_object* v___x_467_; 
v___x_462_ = lean_ptr_addr(v_x_461_);
v___x_463_ = ((size_t)3ULL);
v___x_464_ = lean_usize_shift_right(v___x_462_, v___x_463_);
v___x_465_ = lean_usize_to_uint64(v___x_464_);
v___x_466_ = lean_uint64_to_usize(v___x_465_);
v___x_467_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(v_x_460_, v___x_466_, v_x_461_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg___boxed(lean_object* v_x_468_, lean_object* v_x_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(v_x_468_, v_x_469_);
lean_dec_ref(v_x_469_);
lean_dec_ref(v_x_468_);
return v_res_470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getCongrInfo___redArg(lean_object* v_f_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
lean_object* v___x_478_; lean_object* v_congrInfo_479_; lean_object* v___x_480_; 
v___x_478_ = lean_st_ref_get(v_a_472_);
v_congrInfo_479_ = lean_ctor_get(v___x_478_, 7);
lean_inc_ref(v_congrInfo_479_);
lean_dec(v___x_478_);
v___x_480_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(v_congrInfo_479_, v_f_471_);
lean_dec_ref(v_congrInfo_479_);
if (lean_obj_tag(v___x_480_) == 1)
{
lean_object* v_val_481_; uint8_t v_tag_482_; 
lean_dec_ref(v_f_471_);
v_val_481_ = lean_ctor_get(v___x_480_, 0);
lean_inc(v_val_481_);
lean_dec_ref_known(v___x_480_, 1);
v_tag_482_ = 0;
struct lean_results_1 _res = {v_val_481_, v_tag_482_};
return _res;
}
else
{
lean_object* v___y_483_; uint8_t v___y_484_; 
lean_dec(v___x_480_);
lean_inc_ref(v_f_471_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_mkCongrInfo___redArg(v_f_471_, v_a_473_, v_a_474_, v_a_475_, v_a_476_);
v___y_483_ = _res.v0;
v___y_484_ = _res.v1;
}
if (v___y_484_ == 0)
{
lean_object* v___x_485_; lean_object* v_share_486_; lean_object* v_maxFVar_487_; lean_object* v_proofInstInfo_488_; lean_object* v_proofInstInfoFVar_489_; lean_object* v_letValue_490_; lean_object* v_inferType_491_; lean_object* v_getLevel_492_; lean_object* v_congrInfo_493_; lean_object* v_defEqI_494_; lean_object* v_extensions_495_; lean_object* v_issues_496_; lean_object* v_canon_497_; lean_object* v_instanceOverrides_498_; uint8_t v_debug_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_509_; 
v___x_485_ = lean_st_ref_take(v_a_472_);
v_share_486_ = lean_ctor_get(v___x_485_, 0);
v_maxFVar_487_ = lean_ctor_get(v___x_485_, 1);
v_proofInstInfo_488_ = lean_ctor_get(v___x_485_, 2);
v_proofInstInfoFVar_489_ = lean_ctor_get(v___x_485_, 3);
v_letValue_490_ = lean_ctor_get(v___x_485_, 4);
v_inferType_491_ = lean_ctor_get(v___x_485_, 5);
v_getLevel_492_ = lean_ctor_get(v___x_485_, 6);
v_congrInfo_493_ = lean_ctor_get(v___x_485_, 7);
v_defEqI_494_ = lean_ctor_get(v___x_485_, 8);
v_extensions_495_ = lean_ctor_get(v___x_485_, 9);
v_issues_496_ = lean_ctor_get(v___x_485_, 10);
v_canon_497_ = lean_ctor_get(v___x_485_, 11);
v_instanceOverrides_498_ = lean_ctor_get(v___x_485_, 12);
v_debug_499_ = lean_ctor_get_uint8(v___x_485_, sizeof(void*)*13);
v_isSharedCheck_509_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_509_ == 0)
{
v___x_501_ = v___x_485_;
v_isShared_502_ = v_isSharedCheck_509_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_instanceOverrides_498_);
lean_inc(v_canon_497_);
lean_inc(v_issues_496_);
lean_inc(v_extensions_495_);
lean_inc(v_defEqI_494_);
lean_inc(v_congrInfo_493_);
lean_inc(v_getLevel_492_);
lean_inc(v_inferType_491_);
lean_inc(v_letValue_490_);
lean_inc(v_proofInstInfoFVar_489_);
lean_inc(v_proofInstInfo_488_);
lean_inc(v_maxFVar_487_);
lean_inc(v_share_486_);
lean_dec(v___x_485_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_509_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v___x_503_; lean_object* v___x_505_; 
lean_inc(v___y_483_);
v___x_503_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1___redArg(v_congrInfo_493_, v_f_471_, v___y_483_);
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 7, v___x_503_);
v___x_505_ = v___x_501_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v_share_486_);
lean_ctor_set(v_reuseFailAlloc_508_, 1, v_maxFVar_487_);
lean_ctor_set(v_reuseFailAlloc_508_, 2, v_proofInstInfo_488_);
lean_ctor_set(v_reuseFailAlloc_508_, 3, v_proofInstInfoFVar_489_);
lean_ctor_set(v_reuseFailAlloc_508_, 4, v_letValue_490_);
lean_ctor_set(v_reuseFailAlloc_508_, 5, v_inferType_491_);
lean_ctor_set(v_reuseFailAlloc_508_, 6, v_getLevel_492_);
lean_ctor_set(v_reuseFailAlloc_508_, 7, v___x_503_);
lean_ctor_set(v_reuseFailAlloc_508_, 8, v_defEqI_494_);
lean_ctor_set(v_reuseFailAlloc_508_, 9, v_extensions_495_);
lean_ctor_set(v_reuseFailAlloc_508_, 10, v_issues_496_);
lean_ctor_set(v_reuseFailAlloc_508_, 11, v_canon_497_);
lean_ctor_set(v_reuseFailAlloc_508_, 12, v_instanceOverrides_498_);
lean_ctor_set_uint8(v_reuseFailAlloc_508_, sizeof(void*)*13, v_debug_499_);
v___x_505_ = v_reuseFailAlloc_508_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
lean_object* v___x_506_; uint8_t v_tag_507_; 
v___x_506_ = lean_st_ref_put(v_a_472_, v___x_505_);
v_tag_507_ = 0;
struct lean_results_1 _res = {v___y_483_, v_tag_507_};
return _res;
}
}
}
else
{
lean_dec_ref(v_f_471_);
struct lean_results_1 _res = {v___y_483_, v___y_484_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___redArg___boxed(lean_object* v_f_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_){
_start:
{
lean_object* v_res_517_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getCongrInfo___redArg(v_f_510_, v_a_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_);
v_res_517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_517_, 0, _res.v0);
}
lean_dec(v_a_515_);
lean_dec_ref(v_a_514_);
lean_dec(v_a_513_);
lean_dec_ref(v_a_512_);
lean_dec(v_a_511_);
return v_res_517_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_getCongrInfo(lean_object* v_f_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_){
_start:
{
return l_Lean_Meta_Sym_getCongrInfo___redArg(v_f_518_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getCongrInfo___boxed(lean_object* v_f_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_){
_start:
{
lean_object* v_res_536_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getCongrInfo(v_f_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_);
v_res_536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_536_, 0, _res.v0);
}
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
lean_dec(v_a_530_);
lean_dec_ref(v_a_529_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0(lean_object* v_00_u03b2_537_, lean_object* v_x_538_, lean_object* v_x_539_){
_start:
{
lean_object* v___x_540_; 
v___x_540_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___redArg(v_x_538_, v_x_539_);
return v___x_540_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0___boxed(lean_object* v_00_u03b2_541_, lean_object* v_x_542_, lean_object* v_x_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0(v_00_u03b2_541_, v_x_542_, v_x_543_);
lean_dec_ref(v_x_543_);
lean_dec_ref(v_x_542_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1(lean_object* v_00_u03b2_545_, lean_object* v_x_546_, lean_object* v_x_547_, lean_object* v_x_548_){
_start:
{
lean_object* v___x_549_; 
v___x_549_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1___redArg(v_x_546_, v_x_547_, v_x_548_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0(lean_object* v_00_u03b2_550_, lean_object* v_x_551_, size_t v_x_552_, lean_object* v_x_553_){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___redArg(v_x_551_, v_x_552_, v_x_553_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0___boxed(lean_object* v_00_u03b2_555_, lean_object* v_x_556_, lean_object* v_x_557_, lean_object* v_x_558_){
_start:
{
size_t v_x_2648__boxed_559_; lean_object* v_res_560_; 
v_x_2648__boxed_559_ = lean_unbox_usize(v_x_557_);
lean_dec(v_x_557_);
v_res_560_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0(v_00_u03b2_555_, v_x_556_, v_x_2648__boxed_559_, v_x_558_);
lean_dec_ref(v_x_558_);
lean_dec_ref(v_x_556_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2(lean_object* v_00_u03b2_561_, lean_object* v_x_562_, size_t v_x_563_, size_t v_x_564_, lean_object* v_x_565_, lean_object* v_x_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___redArg(v_x_562_, v_x_563_, v_x_564_, v_x_565_, v_x_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2___boxed(lean_object* v_00_u03b2_568_, lean_object* v_x_569_, lean_object* v_x_570_, lean_object* v_x_571_, lean_object* v_x_572_, lean_object* v_x_573_){
_start:
{
size_t v_x_2659__boxed_574_; size_t v_x_2660__boxed_575_; lean_object* v_res_576_; 
v_x_2659__boxed_574_ = lean_unbox_usize(v_x_570_);
lean_dec(v_x_570_);
v_x_2660__boxed_575_ = lean_unbox_usize(v_x_571_);
lean_dec(v_x_571_);
v_res_576_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2(v_00_u03b2_568_, v_x_569_, v_x_2659__boxed_574_, v_x_2660__boxed_575_, v_x_572_, v_x_573_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_577_, lean_object* v_keys_578_, lean_object* v_vals_579_, lean_object* v_heq_580_, lean_object* v_k_581_, lean_object* v_miss_582_, size_t v_i_583_){
_start:
{
lean_object* v___x_584_; 
v___x_584_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___redArg(v_keys_578_, v_vals_579_, v_k_581_, v_miss_582_, v_i_583_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_585_, lean_object* v_keys_586_, lean_object* v_vals_587_, lean_object* v_heq_588_, lean_object* v_k_589_, lean_object* v_miss_590_, lean_object* v_i_591_){
_start:
{
size_t v_i_boxed_592_; lean_object* v_res_593_; 
v_i_boxed_592_ = lean_unbox_usize(v_i_591_);
lean_dec(v_i_591_);
v_res_593_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getCongrInfo_spec__0_spec__0_spec__1(v_00_u03b2_585_, v_keys_586_, v_vals_587_, v_heq_588_, v_k_589_, v_miss_590_, v_i_boxed_592_);
lean_dec(v_miss_590_);
lean_dec_ref(v_k_589_);
lean_dec_ref(v_vals_587_);
lean_dec_ref(v_keys_586_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_594_, lean_object* v_n_595_, lean_object* v_k_596_, lean_object* v_v_597_){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4___redArg(v_n_595_, v_k_596_, v_v_597_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_599_, size_t v_depth_600_, lean_object* v_keys_601_, lean_object* v_vals_602_, lean_object* v_heq_603_, lean_object* v_i_604_, lean_object* v_entries_605_){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___redArg(v_depth_600_, v_keys_601_, v_vals_602_, v_i_604_, v_entries_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_607_, lean_object* v_depth_608_, lean_object* v_keys_609_, lean_object* v_vals_610_, lean_object* v_heq_611_, lean_object* v_i_612_, lean_object* v_entries_613_){
_start:
{
size_t v_depth_boxed_614_; lean_object* v_res_615_; 
v_depth_boxed_614_ = lean_unbox_usize(v_depth_608_);
lean_dec(v_depth_608_);
v_res_615_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__5(v_00_u03b2_607_, v_depth_boxed_614_, v_keys_609_, v_vals_610_, v_heq_611_, v_i_612_, v_entries_613_);
lean_dec_ref(v_vals_610_);
lean_dec_ref(v_keys_609_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_616_, lean_object* v_x_617_, lean_object* v_x_618_, lean_object* v_x_619_, lean_object* v_x_620_){
_start:
{
lean_object* v___x_621_; 
v___x_621_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_getCongrInfo_spec__1_spec__2_spec__4_spec__5___redArg(v_x_617_, v_x_618_, v_x_619_, v_x_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0(lean_object* v_a_624_, lean_object* v_a_625_){
_start:
{
if (!lean_is_scalar(v_a_624_))
{
lean_object* v_head_627_; lean_object* v_tail_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_643_; 
v_head_627_ = lean_ctor_get(v_a_624_, 0);
v_tail_628_ = lean_ctor_get(v_a_624_, 1);
v_isSharedCheck_643_ = !lean_is_exclusive(v_a_624_);
if (v_isSharedCheck_643_ == 0)
{
v___x_630_ = v_a_624_;
v_isShared_631_ = v_isSharedCheck_643_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_tail_628_);
lean_inc(v_head_627_);
lean_dec(v_a_624_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_643_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v___y_633_; uint8_t v___x_640_; 
v___x_640_ = lean_unbox(v_head_627_);
lean_dec(v_head_627_);
if (v___x_640_ == 0)
{
lean_object* v___x_641_; 
v___x_641_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__0));
v___y_633_ = v___x_641_;
goto v___jp_632_;
}
else
{
lean_object* v___x_642_; 
v___x_642_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0___closed__1));
v___y_633_ = v___x_642_;
goto v___jp_632_;
}
v___jp_632_:
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
lean_inc_ref(v___y_633_);
v___x_634_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_634_, 0, v___y_633_);
v___x_635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_635_, 0, v___x_634_);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 1, v_a_625_);
lean_ctor_set(v___x_630_, 0, v___x_635_);
v___x_637_ = v___x_630_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v___x_635_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v_a_625_);
v___x_637_ = v_reuseFailAlloc_639_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
v_a_624_ = v_tail_628_;
v_a_625_ = v___x_637_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_626_; 
v___x_626_ = l_List_reverse___redArg(v_a_625_);
return v___x_626_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4(void){
_start:
{
lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_650_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__3));
v___x_651_ = l_Lean_stringToMessageData(v___x_650_);
return v___x_651_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6(void){
_start:
{
lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_653_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__5));
v___x_654_ = l_Lean_stringToMessageData(v___x_653_);
return v___x_654_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8(void){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__7));
v___x_657_ = l_Lean_stringToMessageData(v___x_656_);
return v___x_657_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_659_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__9));
v___x_660_ = l_Lean_stringToMessageData(v___x_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData(lean_object* v_x_661_){
_start:
{
switch(lean_obj_tag(v_x_661_))
{
case 0:
{
lean_object* v___x_662_; 
v___x_662_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__2));
return v___x_662_;
}
case 1:
{
lean_object* v_prefixSize_663_; lean_object* v_suffixSize_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_681_; 
v_prefixSize_663_ = lean_ctor_get(v_x_661_, 0);
v_suffixSize_664_ = lean_ctor_get(v_x_661_, 1);
v_isSharedCheck_681_ = !lean_is_exclusive(v_x_661_);
if (v_isSharedCheck_681_ == 0)
{
v___x_666_ = v_x_661_;
v_isShared_667_ = v_isSharedCheck_681_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_suffixSize_664_);
lean_inc(v_prefixSize_663_);
lean_dec(v_x_661_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_681_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_673_; 
v___x_668_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4, &l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4_once, _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__4);
v___x_669_ = l_Nat_reprFast(v_prefixSize_663_);
lean_dec(v_prefixSize_663_);
v___x_670_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_670_, 0, v___x_669_);
v___x_671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_671_, 0, v___x_670_);
if (v_isShared_667_ == 0)
{
lean_ctor_set_tag(v___x_666_, 8);
lean_ctor_set(v___x_666_, 1, v___x_671_);
lean_ctor_set(v___x_666_, 0, v___x_668_);
v___x_673_ = v___x_666_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v___x_671_);
v___x_673_ = v_reuseFailAlloc_680_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_674_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6, &l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6_once, _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__6);
v___x_675_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_675_, 0, v___x_673_);
lean_ctor_set(v___x_675_, 1, v___x_674_);
v___x_676_ = l_Nat_reprFast(v_suffixSize_664_);
lean_dec(v_suffixSize_664_);
v___x_677_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_677_, 0, v___x_676_);
v___x_678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_678_, 0, v___x_677_);
v___x_679_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_679_, 0, v___x_675_);
lean_ctor_set(v___x_679_, 1, v___x_678_);
return v___x_679_;
}
}
}
case 2:
{
lean_object* v_rewritable_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; 
v_rewritable_682_ = lean_ctor_get(v_x_661_, 0);
lean_inc_ref(v_rewritable_682_);
lean_dec_ref_known(v_x_661_, 1);
v___x_683_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8, &l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8_once, _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__8);
v___x_684_ = lean_array_to_list(v_rewritable_682_);
v___x_685_ = lean_box(0);
v___x_686_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData_spec__0(v___x_684_, v___x_685_);
v___x_687_ = l_Lean_MessageData_ofList(v___x_686_);
v___x_688_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_688_, 0, v___x_683_);
lean_ctor_set(v___x_688_, 1, v___x_687_);
return v___x_688_;
}
case 3:
{
lean_object* v_thm_689_; lean_object* v___x_691_; uint8_t v_isShared_692_; uint8_t v_isSharedCheck_699_; 
v_thm_689_ = lean_ctor_get(v_x_661_, 0);
v_isSharedCheck_699_ = !lean_is_exclusive(v_x_661_);
if (v_isSharedCheck_699_ == 0)
{
lean_object* v_unused_700_; 
v_unused_700_ = lean_ctor_get(v_x_661_, 1);
lean_dec(v_unused_700_);
v___x_691_ = v_x_661_;
v_isShared_692_ = v_isSharedCheck_699_;
goto v_resetjp_690_;
}
else
{
lean_inc(v_thm_689_);
lean_dec(v_x_661_);
v___x_691_ = lean_box(0);
v_isShared_692_ = v_isSharedCheck_699_;
goto v_resetjp_690_;
}
v_resetjp_690_:
{
lean_object* v_proof_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_697_; 
v_proof_693_ = lean_ctor_get(v_thm_689_, 1);
lean_inc_ref(v_proof_693_);
lean_dec_ref(v_thm_689_);
v___x_694_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10, &l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10_once, _init_l___private_Lean_Meta_Sym_Simp_CongrInfo_0__Lean_Meta_Sym_CongrInfo_toMessageData___closed__10);
v___x_695_ = l_Lean_MessageData_ofExpr(v_proof_693_);
if (v_isShared_692_ == 0)
{
lean_ctor_set_tag(v___x_691_, 8);
lean_ctor_set(v___x_691_, 1, v___x_695_);
lean_ctor_set(v___x_691_, 0, v___x_694_);
v___x_697_ = v___x_691_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v___x_695_);
v___x_697_ = v_reuseFailAlloc_698_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
return v___x_697_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectLooseBVars(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_CongrInfo(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectLooseBVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_CongrInfo(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectLooseBVars(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_CongrInfo(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectLooseBVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_CongrInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_CongrInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_CongrInfo(builtin);
}
#ifdef __cplusplus
}
#endif
